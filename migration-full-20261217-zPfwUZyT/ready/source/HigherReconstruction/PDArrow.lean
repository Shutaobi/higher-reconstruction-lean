import HigherReconstruction.PDSlices

/-!
# Continuous chain maps of weak dual complexes

A continuous map is not assumed to have any continuous inverse or
homotopy. `discrete_of_continuous` gets exactly an ordinary discrete
predual chain map. `Good` asks only for the underlying quasi-isomorphism.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct
universe u
variable {k : Type u} [Field k] {V W Z : Type u}
  [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

namespace Discrete
variable (A : Discrete k V)

def slice (n : ℤ) : Submodule k (Dual k V) where
  carrier := {f | ∀ j, j ≠ n → ∀ x ∈ A.C j, f x = 0}
  zero_mem' := by intro j _ x _; rfl
  add_mem' := by
    intro f g hf hg j hj x hx
    exact (congrArg₂ (·+·) (hf j hj x hx) (hg j hj x hx)).trans (add_zero _)
  smul_mem' := by
    intro c f hf j hj x hx
    change c • f x = 0
    rw [hf j hj x hx, smul_zero]

def pc : Grading k (Dual k V) where
  C := A.slice
  d := transpose A.d
  sq := by
    intro f; ext x
    change f (A.d (A.d x)) = 0
    rw [A.sq,map_zero]
  shift := by
    intro n f hf j hj x hx
    exact hf (j-1) (by omega) (A.d x) (A.shift hx)

theorem restrict_mem (n : ℤ) (l : Dual k V) : transpose (A.proj n) l ∈ A.pc.C n := by
  intro j hj x hx
  rw [transpose_apply,A.proj_ne hx hj,map_zero]

theorem pc_mem {n : ℤ} {f : Dual k V} :
    f ∈ A.pc.C n ↔ ∀ x, f x = f (A.proj n x) := by
  constructor
  · intro h
    exact A.generate (fun x => f x = f (A.proj n x))
      (by simp only [map_zero]) (fun _ _ a b => by simp only [map_add,← a,← b])
      (fun m v hv => by
        change f v = f (A.proj n v)
        by_cases hn : m = n
        · subst m; rw [A.proj_same hv]
        · rw [A.proj_ne hv hn,map_zero,h m hn v hv])
  · intro h m hm x hx
    exact (h x).trans (by rw [A.proj_ne hx hm,map_zero])

theorem pc_nonpos {n : ℤ} {f : Dual k V} (hn : 0 < n) (hf : f ∈ A.pc.C n) : f = 0 := by
  ext x
  rw [A.pc_mem.mp hf x,A.nonpos hn (A.image n x),map_zero,LinearMap.zero_apply]

end Discrete

structure Arrow (A : Discrete k V) (B : Discrete k W) where
  f : V →ₗ[k] W
  graded : ∀ {n x}, x ∈ A.C n → f x ∈ B.C n
  comm : ∀ x, f (A.d x) = B.d (f x)

variable {A : Discrete k V} {B : Discrete k W} {C : Discrete k Z}

namespace Arrow
variable (F : Arrow A B)

def pc : Chain B.pc A.pc where
  f := transpose F.f
  graded := by
    intro n l hl j hj x hx
    exact hl j hj _ (F.graded hx)
  comm := by
    intro l; ext x
    change l (B.d (F.f x)) = l (F.f (A.d x))
    rw [F.comm]

theorem pc_apply (l : Dual k W) (x : V) : F.pc.f l x = l (F.f x) := rfl

theorem pc_continuous : @Continuous _ _ (weak k W) (weak k V) F.pc.f :=
  transpose_continuous _

def Good : Prop := QuasiIso F.pc

theorem proj_comm (n : ℤ) (x : V) : F.f (A.proj n x) = B.proj n (F.f x) := by
  refine A.generate (fun v => F.f (A.proj n v) = B.proj n (F.f v))
    (by simp only [map_zero]) (fun _ _ p q => by simp only [map_add,p,q]) ?_ x
  intro m v hv
  rw [A.onPiece hv, B.onPiece (F.graded hv)]
  split <;> simp only [map_zero]

theorem sign_comm (x : V) : F.f (A.sign x) = B.sign (F.f x) := by
  refine A.generate (fun v => F.f (A.sign v) = B.sign (F.f v))
    (by simp only [map_zero]) (fun _ _ p q => by simp only [map_add,p,q]) ?_ x
  intro m v hv
  rw [A.sign_on hv, B.sign_on (F.graded hv), map_smul]

def comp (G : Arrow B C) (F : Arrow A B) : Arrow A C where
  f := G.f.comp F.f
  graded hz := G.graded (F.graded hz)
  comm x := by simp only [LinearMap.comp_apply, F.comm,G.comm]

end Arrow

theorem discrete_of_continuous (T : Chain B.pc A.pc)
    (h : @Continuous _ _ (weak k W) (weak k V) T.f) :
    ∃ F : Arrow A B, F.pc = T := by
  obtain ⟨f,hf,_⟩ := transpose_of_continuous T.f h
  have ha (n : ℤ) (x : V) (hx : x ∈ A.C n) : f x ∈ B.C n := by
    have he : f x = B.proj n (f x) := by
      apply separated (k:=k); intro l
      have hz : ∀ j, j ≠ n → B.proj j (f x) = 0 := by
        intro j hj
        apply separated (k:=k); intro m
        have hs := T.graded (B.restrict_mem j m)
        rw [hf] at hs
        rw [map_zero]
        exact hs n (Ne.symm hj) x hx
      have gen : ∀ y : W, (∀ j, l (B.proj j y) = 0) → l y = 0 := by
        intro y hy
        have ex : ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t → l y = ∑ j ∈ t, l (B.proj j y) := by
          refine B.generate (fun z => ∃ s : Finset ℤ, ∀ t : Finset ℤ, s ⊆ t →
            l z = ∑ j ∈ t, l (B.proj j z)) ?_ ?_ ?_ y
          · exact ⟨∅, fun t _ => by simp⟩
          · rintro u v ⟨s,hs⟩ ⟨t,ht⟩
            refine ⟨s ∪ t,fun w hw => ?_⟩
            simp only [map_add,Finset.sum_add_distrib]
            rw [hs w (Finset.subset_union_left.trans hw),ht w (Finset.subset_union_right.trans hw)]
          · intro i z hz
            refine ⟨{i},fun t ht => ?_⟩
            rw [Finset.sum_eq_single_of_mem i (ht (Finset.mem_singleton_self _))]
            · rw [B.proj_same hz]
            · intro j _ hji
              rw [B.proj_ne hz (Ne.symm hji),map_zero]
        obtain ⟨s,hs⟩ := ex
        exact (hs s (by rfl)).trans (Finset.sum_eq_zero (fun j _ => hy j))
      apply sub_eq_zero.mp
      rw [←map_sub]
      apply gen
      intro j
      rw [map_sub]
      by_cases hj : n = j
      · subst j; rw [B.proj_same (B.image n _),sub_self,map_zero]
      · rw [hz j (Ne.symm hj),B.proj_ne (B.image n _) hj,sub_self,map_zero]
    rw [he]; exact B.image n _
  have hb (x : V) : f (A.d x) = B.d (f x) := by
    apply separated (k:=k); intro l
    have e := T.comm l
    rw [hf] at e
    exact (congrArg (fun m : Dual k V => m x) e).symm
  refine ⟨⟨f,fun {n x} => ha n x,hb⟩,?_⟩
  cases T; cases hf; rfl

#print axioms discrete_of_continuous
#print axioms Arrow.pc_continuous
#print axioms Arrow.sign_comm
end HigherReconstruction.PCDual

