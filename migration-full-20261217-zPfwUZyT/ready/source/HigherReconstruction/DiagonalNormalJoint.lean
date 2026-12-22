import HigherReconstruction.DiagonalNormalVectorLift
import HigherReconstruction.DiagonalNormalDirect
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

variable {P : Pieces k A} {X Y Z W : Type}
    [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] [AddCommGroup W] [Module k W]
    {d e p r t : ℤ}

namespace Components
variable {G H : ℤ → Submodule k X} {L : ℤ → Submodule k Y}

def Joint (G H : ℤ → Submodule k X) : Prop :=
  ∀ p, G p ≤ ⨆ q, G p ⊓ H q

theorem Joint.all (a : Joint G H) {x : X} (hx : x ∈ G p)
    (C : X → Prop) (gen : ∀ q x, x ∈ G p → x ∈ H q → C x)
    (zero : C 0) (add : ∀ x y, C x → C y → C (x+y)) : C x :=
  Submodule.iSup_induction (fun q => G p ⊓ H q) (motive:=C) (a p hx)
    (fun q z hz => gen q z hz.1 hz.2) zero add

theorem Joint.extract_mem (a : Joint G H) {x : X} (hx : x ∈ G p)
    (h : DirectSum.IsInternal H) (q : ℤ) : extract h q x ∈ G p := by
  refine a.all hx (fun z => extract h q z ∈ G p) ?_ ?_ ?_
  · intro t z hz ht
    rw [extract_at h q ht];split
    · exact hz
    · exact Submodule.zero_mem _
  · simp
  · intro u v hu hv;rw [map_add];exact Submodule.add_mem _ hu hv

theorem extract_mem (h : DirectSum.IsInternal H) (p : ℤ) (x : X) : extract h p x ∈ H p := by
  refine Submodule.iSup_induction H (motive:=fun z => extract h p z ∈ H p)
    (show x ∈ ⨆ n,H n by rw [h.submodule_iSup_eq_top];exact Submodule.mem_top) ?_ ?_ ?_
  · intro q z hz
    rw [extract_at h p hz]
    split
    · rename_i e;subst q;exact hz
    · exact Submodule.zero_mem _
  · simp
  · intro u v hu hv;rw [map_add];exact Submodule.add_mem _ hu hv

theorem through (h : DirectSum.IsInternal H) (l : DirectSum.IsInternal L)
    (f : X →ₗ[k] Y) (d : ℤ) (hf : ∀ {q x}, x ∈ H q → f x ∈ L (d+q))
    (r : ℤ) (x : X) : extract l (d+r) (f x) = f (extract h r x) := by
  refine Submodule.iSup_induction H (motive:=fun z => extract l (d+r) (f z) = f (extract h r z))
    (show x ∈ ⨆ n,H n by rw [h.submodule_iSup_eq_top];exact Submodule.mem_top) ?_ ?_ ?_
  · intro q z hz
    rw [extract_at l _ (hf hz), extract_at h _ hz]
    by_cases e : q=r
    · subst q;rw [if_pos rfl,if_pos rfl]
    · rw [if_neg (by omega),if_neg e,map_zero]
  · simp
  · intro u v hu hv;rw [map_add,map_add,hu,hv,map_add,map_add]

theorem joint_outer {P Q : Pieces k A} (a : Joint P.G Q.G) (n : ℕ) :
    Joint (P.grade n) (Q.grade n) := by
  induction n with
  | zero =>
    intro p
    apply Submodule.span_le.mpr
    rintro _ ⟨x,w,y,r,e,s,hx,_,hy,he,rfl⟩
    rw [show w=empty A from Subsingleton.elim _ _]
    simp only [width,Finset.univ_eq_empty,sum_empty,add_zero] at he
    refine a.all hx (fun u => term u (empty A) y ∈ ⨆ q,P.grade 0 p ⊓ Q.grade 0 q) ?_ ?_ ?_
    · intro t u hu gu
      refine a.all hy (fun v => term u (empty A) v ∈ ⨆ q,P.grade 0 p ⊓ Q.grade 0 q) ?_ ?_ ?_
      · intro j v hv gv
        apply le_iSup (fun q => P.grade 0 p ⊓ Q.grade 0 q) (t+j)
        exact ⟨P.empty_grade hu hv he,Q.empty_grade gu gv rfl⟩
      · simp [term,outer]
      · intro b c hb hc
        rw [term,outer,TensorProduct.tmul_add,TensorProduct.tmul_add]
        exact Submodule.add_mem _ hb hc
    · simp [term,outer]
    · intro b c hb hc;rw [term,outer,TensorProduct.add_tmul];exact Submodule.add_mem _ hb hc
  | succ n ih =>
    intro p
    apply Submodule.span_le.mpr
    rintro _ ⟨x,w,y,r,e,s,hx,hw,hy,he,rfl⟩
    rw [term_insert x y w]
    rw [width_tail] at he
    let t := term (k:=k) (w 0) (rest w) y
    have ht := P.atom (v:=rest w) (e:=rest e) (hw 0) (fun i => hw i.succ) hy rfl
    let U := ⨆ q, P.grade (n+1) p ⊓ Q.grade (n+1) q
    refine a.all hx (fun u => Pieces.joinLinear n u t ∈ U) ?_ ?_ ?_
    · intro j u hu gu
      refine ih.all ht (fun v => insertAt n u v ∈ U) ?_ ?_ ?_
      · intro m v hv gv
        apply le_iSup (fun q => P.grade (n+1) p ⊓ Q.grade (n+1) q) (j+m-1)
        exact ⟨P.insert_grade hu hv (by omega),Q.insert_grade gu gv rfl⟩
      · simp
      · intro v z hv hz;rw [map_add];exact Submodule.add_mem _ hv hz
    · simp
    · intro b c hb hc;rw [map_add,LinearMap.add_apply];exact Submodule.add_mem _ hb hc

#print axioms Joint.extract_mem
#print axioms through
#print axioms joint_outer
end Components
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
