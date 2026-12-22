import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! Multiplicative version of the finite-projective End comparison.
Conjugating by the given genuine section comparison preserves the
End algebra. The pure tensor formula reads the original sections. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u

private def actualDLinearEndConj {D P Q : Type u} [CommRing D]
    [AddCommGroup P] [AddCommGroup Q] [Module D P] [Module D Q]
    (e : P ≃ₗ[D] Q) : Module.End D P ≃ₐ[D] Module.End D Q where
  toFun := e.arrowCongr e
  invFun := (e.arrowCongr e).symm
  left_inv := (e.arrowCongr e).left_inv
  right_inv := (e.arrowCongr e).right_inv
  map_mul' f g := by
    apply LinearMap.ext
    intro x
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]
  map_add' := (e.arrowCongr e).map_add
  commutes' d := by
    apply LinearMap.ext
    intro x
    change e (d • e.symm x) = d • x
    rw [e.map_smul, e.apply_symm_apply]

variable {R D M N : Type u} [CommRing R] [CommRing D] [Algebra R D]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable [AddCommGroup N] [Module D N]

def actualProjectiveEndPullbackAlg (e : D ⊗[R] M ≃ₗ[D] N) :
    D ⊗[R] Module.End R M ≃ₐ[D] Module.End D N :=
  (projectiveEnd R D M).trans (actualDLinearEndConj e)

theorem actualProjectiveEndPullbackAlg_tmul
    (e : D ⊗[R] M ≃ₗ[D] N) (a : D) (f : Module.End R M) (x : M) :
    actualProjectiveEndPullbackAlg e (a ⊗ₜ[R] f) (e ((1 : D) ⊗ₜ[R] x)) =
      a • e ((1 : D) ⊗ₜ[R] f x) := by
  change e (projectiveEnd R D M (a ⊗ₜ[R] f) (e.symm (e ((1 : D) ⊗ₜ[R] x)))) = _
  have read : projectiveEnd R D M (a ⊗ₜ[R] f) = a • f.baseChange D := end_tmul D a f
  rw [read, e.symm_apply_apply, LinearMap.smul_apply, LinearMap.baseChange_tmul, e.map_smul]

#print axioms actualProjectiveEndPullbackAlg
#print axioms actualProjectiveEndPullbackAlg_tmul
end HigherReconstruction.D5ActualAffine
end
