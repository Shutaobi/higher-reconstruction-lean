import HigherReconstruction.HHBarCharSupport

set_option linter.unusedSectionVars false

/-! The constant component of an actual coordinate contraction is enough
to test an entire factor of every closed exterior expression. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Residual
open CompletedDiagonalOperators KoszulExteriorCone

variable {R T I : Type*} [CommRing R] [CommRing T] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

variable (φ : R →+* T)

omit [Fintype I] in
theorem reduce_put (i : I) (x : Forms R I) :
    reduce φ (put R i x) = put T i (reduce φ x) := by
  have hv : (fun j => φ ((Pi.single i 1 : I → R) j)) = Pi.single i 1 := by
    funext j
    by_cases e : i = j
    · subst j; rw [Pi.single_eq_same,Pi.single_eq_same,map_one]
    · rw [Pi.single_eq_of_ne (Ne.symm e),Pi.single_eq_of_ne (Ne.symm e),map_zero]
  rw [put,put,wedge_apply,wedge_apply,map_mul,reduce_ι,hv]

theorem reduce_take (j : I) (x : Forms R I) :
    reduce φ (take R j x) = take T j (reduce φ x) := by
  induction x using axes with
  | one =>
    rw [map_one (reduce (I:=I) φ)]
    have rz : take R j 1 = 0 := CliffordAlgebra.contractLeft_one 0 _
    have tz : take T j 1 = 0 := CliffordAlgebra.contractLeft_one 0 _
    rw [rz,tz,map_zero]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [map_smul,reduce_smul,reduce_smul,map_smul,hx]
  | step i x hx =>
    rw [take_put,map_sub,reduce_put,reduce_put,take_put,hx]
    split_ifs <;> simp only [map_zero]

theorem reduce_aug (x : Forms R I) : aug (reduce φ x) = φ (aug x) := by
  induction x using axes with
  | one => rw [map_one,map_one,map_one,map_one]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]
  | smul r x hx => rw [reduce_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,map_mul,hx]
  | step i x hx =>
    rw [reduce_put,put,put,wedge_apply,wedge_apply,map_mul,map_mul,aug_ι,aug_ι,zero_mul,zero_mul,map_zero]

theorem eliminate (d : Module.Dual R (I → R)) (j : I)
    (van : ∀ x : Forms R I, contract d x = 0 → φ (aug (take R j x)) = 0)
    (z : Forms R I) (hz : contract d z = 0) : take T j (reduce φ z) = 0 := by
  refine detect (fun y => ∃ x : Forms R I, contract d x = 0 ∧ y = take T j (reduce φ x))
    ?_ ?_ _ ⟨z,hz,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ i
    refine ⟨-take R i x,?_,?_⟩
    · rw [map_neg]
      have e : contract d (take R i x) = -take R i (contract d x) :=
        CliffordAlgebra.contractLeft_comm d (LinearMap.proj i) x
      rw [e,hx,map_zero,neg_zero,neg_zero]
    · rw [map_neg,reduce_take,map_neg]
      exact CliffordAlgebra.contractLeft_comm (Q:=0) (R:=T) (M:=I → T)
        (LinearMap.proj i) (LinearMap.proj j) (reduce φ x)
  · rintro _ ⟨x,hx,rfl⟩
    rw [← reduce_take,reduce_aug]
    exact van _ hx

open KoszulHessian
theorem relation (w : Option I → R) (x : Forms R (Option I))
    (hx : contract (row w) x = 0) :
    ∑ i, w i * aug (take R i x) = 0 := by
  have e : row w = ∑ i, w i • (LinearMap.proj i : Module.Dual R (Option I → R)) := by
    apply LinearMap.ext
    intro v
    rw [row_apply,LinearMap.sum_apply]
    simp only [LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul]
  have h := congrArg (fun y : Forms R (Option I) => aug y) hx
  dsimp only at h
  rw [e,map_sum,LinearMap.sum_apply,map_sum,map_zero] at h
  simpa only [map_smul,LinearMap.smul_apply,smul_eq_mul,take] using h

#print axioms eliminate
#print axioms relation
end HigherReconstruction.Characteristic.Residual
