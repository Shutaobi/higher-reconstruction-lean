import D5ActualTensorBaseInterchange
import D5ActualProjectiveEndPullbackRing

/-! The original base change of a finite projective chart End algebra
is the true End algebra after the chart's actual ring scalar change.
Its marked element 1⊗e₀ acts through the actual pulled-back unit and
projection once those original arrows are read on the same sections. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A R D M N : Type u} [CommRing B] [CommRing A] [CommRing R] [CommRing D]
variable [Algebra B A] [Algebra B R] [Algebra R D]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable [AddCommGroup N] [Module D N]
variable [Algebra B (Module.End R M)] [IsScalarTower B R (Module.End R M)]

def actualOuterBaseEndPullbackRing
    (coordinate : (R ⊗[B] A) ≃ₐ[R] D) (sections : (D ⊗[R] M) ≃ₗ[D] N) :
    (A ⊗[B] Module.End R M) ≃+* Module.End D N :=
  (actualTensorBaseInterchange coordinate).trans (actualProjectiveEndPullbackAlg sections).toRingEquiv

theorem actualOuterBaseEndPullbackRing_tmul
    (coordinate : (R ⊗[B] A) ≃ₐ[R] D) (sections : (D ⊗[R] M) ≃ₗ[D] N)
    (a : A) (f : Module.End R M) (x : M) :
    actualOuterBaseEndPullbackRing coordinate sections (a ⊗ₜ[B] f) (sections ((1 : D) ⊗ₜ[R] x)) =
      (coordinate ((1 : R) ⊗ₜ[B] a)) • sections ((1 : D) ⊗ₜ[R] f x) := by
  change actualProjectiveEndPullbackAlg sections (actualTensorBaseInterchange coordinate (a ⊗ₜ[B] f))
    (sections ((1 : D) ⊗ₜ[R] x)) = _
  rw [actualTensorBaseInterchange_tmul]
  exact actualProjectiveEndPullbackAlg_tmul sections _ f x

#print axioms actualOuterBaseEndPullbackRing
#print axioms actualOuterBaseEndPullbackRing_tmul
end HigherReconstruction.D5ActualAffine
end
