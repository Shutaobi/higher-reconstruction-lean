import D5ActualOuterBaseEndPullbackRing

/-! Lift the true chart-wise ring comparison to the actual outer base
algebra. The sole additional square says the chosen affine pullback
coordinate map reads A by the given central scalar map on the actual
target ring. The resulting equivalence keeps the actual A-action;
it is suitable for linear face sums and not just a ring isomorphism. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open scoped TensorProduct
universe u
variable {B A R D M N : Type u} [CommRing B] [CommRing A] [CommRing R] [CommRing D]
variable [Algebra B A] [Algebra B R] [Algebra R D] [Algebra A D]
variable [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Projective R M]
variable [AddCommGroup N] [Module D N]
variable [Algebra B (Module.End R M)] [IsScalarTower B R (Module.End R M)]

def actualOuterBaseEndPullbackAlg
    (coordinate : (R ⊗[B] A) ≃ₐ[R] D) (sections : (D ⊗[R] M) ≃ₗ[D] N)
    (readA : ∀ a : A, coordinate ((1 : R) ⊗ₜ[B] a) = algebraMap A D a) :
    letI : Algebra A (Module.End D N) := Algebra.compHom (Module.End D N) (algebraMap A D)
    (A ⊗[B] Module.End R M) ≃ₐ[A] Module.End D N := by
  letI : Algebra A (Module.End D N) := Algebra.compHom (Module.End D N) (algebraMap A D)
  refine { actualOuterBaseEndPullbackRing coordinate sections with commutes' := ?_ }
  intro a
  change actualProjectiveEndPullbackAlg sections
    (actualTensorBaseInterchange coordinate (a ⊗ₜ[B] (1 : Module.End R M))) =
    algebraMap D (Module.End D N) (algebraMap A D a)
  rw [actualTensorBaseInterchange_tmul, readA]
  exact (actualProjectiveEndPullbackAlg sections).commutes (algebraMap A D a)

theorem actualOuterBaseEndPullbackAlg_tmul
    (coordinate : (R ⊗[B] A) ≃ₐ[R] D) (sections : (D ⊗[R] M) ≃ₗ[D] N)
    (readA : ∀ a : A, coordinate ((1 : R) ⊗ₜ[B] a) = algebraMap A D a)
    (a : A) (f : Module.End R M) (x : M) :
    letI : Algebra A (Module.End D N) := Algebra.compHom (Module.End D N) (algebraMap A D)
    actualOuterBaseEndPullbackAlg coordinate sections readA (a ⊗ₜ[B] f) (sections ((1 : D) ⊗ₜ[R] x)) =
      (algebraMap A D a) • sections ((1 : D) ⊗ₜ[R] f x) := by
  have h := actualOuterBaseEndPullbackRing_tmul coordinate sections a f x
  rw [readA a] at h
  exact h

#print axioms actualOuterBaseEndPullbackAlg
#print axioms actualOuterBaseEndPullbackAlg_tmul
end HigherReconstruction.D5ActualAffine
end
