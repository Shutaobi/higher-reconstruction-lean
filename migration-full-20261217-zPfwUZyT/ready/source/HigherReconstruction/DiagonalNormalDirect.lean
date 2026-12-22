import HigherReconstruction.DiagonalNormalDegree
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

namespace Pieces
variable (P : Pieces k A) {p q r s : ℤ} {a b : A}
  {W : Type} [AddCommMonoid W] [Module k W]

def fromDegree (f : ℤ → A →ₗ[k] W) : A →ₗ[k] W :=
  (DirectSum.toModule k ℤ W fun m => (f m).comp (P.G m).subtype).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap P.G) P.direct).symm.toLinearMap

theorem fromDegree_at (f : ℤ → A →ₗ[k] W) (h : a ∈ P.G r) :
    P.fromDegree f a = f r a := by
  let s := LinearEquiv.ofBijective (DirectSum.coeLinearMap P.G) P.direct
  let z : P.G r := ⟨a,h⟩
  let w := DirectSum.lof k ℤ (fun i => P.G i) r z
  have e : s w = a := DirectSum.coeLinearMap_of P.G r z
  change DirectSum.toModule k ℤ W _ (s.symm a) = _
  conv_lhs => rw [← e,LinearEquiv.symm_apply_apply]
  unfold w
  rw [DirectSum.toModule_lof]
  rfl

def scalarAt (f : ℤ → k) : Outer k A 0 →ₗ[k] Outer k A 0 :=
  TensorProduct.lift (P.fromDegree (W:=Word k A 0 ⊗[k] A →ₗ[k] Outer k A 0) (fun r => (TensorProduct.mk k A _).compl₂
    ((P.byDegree (fun s => f (r+s))).lTensor (Word k A 0))))

theorem scalarAt_zero (f : ℤ → k) (ha : a ∈ P.G r) (hb : b ∈ P.G s)
    (w : Fin 0 → A) : P.scalarAt f (term a w b) = f (r+s) • term a w b := by
  rw [scalarAt,term,outer,TensorProduct.lift.tmul,P.fromDegree_at _ ha]
  change a ⊗ₜ[k] (P.byDegree (fun s => f (r+s))).lTensor _ (letterTensor w ⊗ₜ[k] b) = _
  rw [LinearMap.lTensor_tmul,P.weighted _ hb,TensorProduct.tmul_smul,TensorProduct.tmul_smul]

def joinLinear (n : ℕ) : A →ₗ[k] Outer k A n →ₗ[k] Outer k A (n+1) :=
  attach (n+1)

def weigh : ∀ n, (ℤ → k) → Outer k A n →ₗ[k] Outer k A n
  | 0, f => P.scalarAt f
  | n+1, f => (TensorProduct.lift (P.fromDegree (W:=Outer k A n →ₗ[k] Outer k A (n+1))
      (fun r => (joinLinear n).compl₂ (weigh n (fun q => f (r+q-1)))))).comp (fold n)

theorem weigh_step (f : ℤ → k) (ha : a ∈ P.G r)
    (x b : A) (w : Fin n → A) :
    P.weigh (n+1) f (insertAt n a (term x w b)) =
      insertAt n a (P.weigh n (fun q => f (r+q-1))
        (term (representative (k:=k) (norm x)) w b)) := by
  rw [insert_term,weigh,LinearMap.comp_apply,fold_term,Fin.cons_zero,rest_cons,
    TensorProduct.lift.tmul,P.fromDegree_at _ ha]
  rfl

theorem weigh_term (f : ℤ → k) (ha : a ∈ P.G r)
    {v : Fin n → A} {e : Fin n → ℤ} (hv : ∀ i, v i ∈ P.G (e i)) (hb : b ∈ P.G s) :
    P.weigh n f (term a v b) = f (r+width e+s) • term a v b := by
  induction n generalizing a r f with
  | zero =>
    rw [weigh,P.scalarAt_zero _ ha hb,show width e = 0 by simp [width],add_zero]
  | succ n ih =>
    let w := rest v
    let g := rest e
    let L : Outer k A n →ₗ[k] Outer k A (n+1) :=
      (insertAt n a).comp (P.weigh n (fun q => f (r+q-1)))
    have e₀ : L (term 1 w b) = 0 := by
      dsimp only [L,LinearMap.comp_apply]
      rw [
        ih _ P.unit (v:=w) (e:=g) (fun i => hv i.succ),map_smul,insert_term]
      have H : letterTensor (k:=k) (Fin.cons 1 w : Fin (n+1) → A) = 0 :=
        unit_slot_zero _ 0 (Fin.cons_zero _ _)
      rw [term,outer,H,TensorProduct.zero_tmul,TensorProduct.tmul_zero,smul_zero]
    rw [term_insert a b v,P.weigh_step _ ha]
    refine (drop_rep L w b e₀ (v 0)).trans ?_
    dsimp only [L,LinearMap.comp_apply]
    rw [ih _ (hv 0) (v:=w) (e:=g)
      (fun i => hv i.succ),map_smul,width_tail]
    rw [show r+(e 0 + width g + s)-1 = r+(e 0-1+width (rest e))+s by unfold g;omega]

#print axioms weigh_term
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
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

namespace Pieces
variable (P : Pieces k A) {p q r s : ℤ} {a b : A}

theorem weigh_at (f : ℤ → k) {z : Outer k A n} (h : z ∈ P.grade n p) :
    P.weigh n f z = f p • z := by
  let F : Module.End k (Outer k A n) := P.weigh n f - f p • LinearMap.id
  suffices H : F z ∈ (⊥ : Submodule k (Outer k A n)) by
    unfold F at H
    rw [Submodule.mem_bot,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
      sub_eq_zero] at H
    exact H
  refine P.byAtom _ _ h ?_
  intro x w y u e t hx hw hy he
  unfold F
  rw [Submodule.mem_bot,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.id_apply,
    P.weigh_term _ hx hw hy,he,sub_self]

theorem disjoint (n : ℕ) : iSupIndep (P.grade n) := by
  intro p
  apply Submodule.disjoint_def.mpr
  intro z hz h
  let f (q : ℤ) : k := if q=p then 1 else 0
  have kill : P.weigh n f z = 0 := by
    refine Submodule.iSup_induction (fun q => ⨆ (_ : q ≠ p), P.grade n q)
      (motive:=fun x => P.weigh n f x = 0) h ?_ (map_zero _) ?_
    · intro q x hx
      by_cases b : q=p
      · simp only [b,ne_eq,not_true_eq_false,iSup_false,Submodule.mem_bot] at hx
        simp [hx]
      · have H : x ∈ P.grade n q := (show (⨆ (_ : q ≠ p), P.grade n q) ≤ P.grade n q from iSup_le fun _ => le_rfl) hx
        rw [P.weigh_at _ H,show f q=0 from if_neg b,zero_smul]
    · intro x y hx hy;rw [map_add,hx,hy,zero_add]
  rwa [P.weigh_at _ hz,show f p=1 from if_pos rfl,one_smul] at kill

theorem all_outer {U : Submodule k (Outer k A n)}
    (on : ∀ (x : A) (w : Fin n → A) (y : A), term x w y ∈ U)
    (z : Outer k A n) : z ∈ U := by
  have e : U.mkQ = 0 := term_ext fun a w b => (Submodule.Quotient.mk_eq_zero U).mpr (on a w b)
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun e z)

theorem exhaustive (n : ℕ) : (⨆ p, P.grade n p) = ⊤ := by
  induction n with
  | zero =>
    refine top_unique fun z _ => all_outer ?_ z
    intro x w y
    rw [show w=empty A from Subsingleton.elim _ _]
    refine P.all (fun a => term a (empty A) y ∈ ⨆ p, P.grade 0 p) x ?_ ?_ ?_
    · intro r a ha
      refine P.all (fun b => term a (empty A) b ∈ ⨆ p, P.grade 0 p) y ?_ ?_ ?_
      · intro s b hb
        exact (le_iSup (P.grade 0) (r+s)) (P.empty_grade ha hb rfl)
      · simp [term,outer]
      · intro b c hb hc
        rw [term,outer,TensorProduct.tmul_add,TensorProduct.tmul_add]
        exact Submodule.add_mem _ hb hc
    · simp [term,outer]
    · intro a b ha hb
      rw [term,outer,TensorProduct.add_tmul]
      exact Submodule.add_mem _ ha hb
  | succ n ih =>
    refine top_unique fun z _ => all_outer ?_ z
    intro x w y
    rw [term_insert x y w]
    let t := term (k:=k) (w 0) (rest w) y
    refine P.all (fun a => joinLinear n a t ∈ ⨆ p, P.grade (n+1) p) x ?_ ?_ ?_
    · intro r a ha
      refine Submodule.iSup_induction (P.grade n)
        (motive:=fun b => insertAt n a b ∈ ⨆ p, P.grade (n+1) p)
        (show t ∈ ⨆ p, P.grade n p by rw [ih];exact Submodule.mem_top) ?_ ?_ ?_
      · intro p b hb
        exact (le_iSup (P.grade (n+1)) (r+p-1)) (P.insert_grade ha hb rfl)
      · simp
      · intro b c hb hc;rw [map_add];exact Submodule.add_mem _ hb hc
    · simp
    · intro a b ha hb
      rw [map_add,LinearMap.add_apply]
      exact Submodule.add_mem _ ha hb

theorem grading (n : ℕ) : DirectSum.IsInternal (P.grade n) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (P.disjoint n) (P.exhaustive n)

#print axioms disjoint
#print axioms exhaustive
#print axioms grading
end Pieces
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
