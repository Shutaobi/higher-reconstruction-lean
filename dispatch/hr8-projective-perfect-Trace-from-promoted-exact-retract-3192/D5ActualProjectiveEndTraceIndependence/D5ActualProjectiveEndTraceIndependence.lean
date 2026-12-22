import D5ActualProjectiveEndTracePairing

/-! The perfect pairing on a finite projective endomorphism ring
uses no choice of its finite free retract. The two rectangular
comparison maps compare the traces of the same endomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v w v' w'
variable {R : Type u} {M : Type v'} {L : Type w'} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup L] [Module R L]

theorem actualEndSandwich_mul
    (i : M →ₗ[R] L) (p : L →ₗ[R] M) (split : p.comp i = LinearMap.id)
    (f g : Module.End R M) :
    actualEndSandwich i p (f * g) = actualEndSandwich i p f * actualEndSandwich i p g := by
  apply LinearMap.ext
  intro x
  have hp (m : M) : p (i m) = m := LinearMap.congr_fun split m
  change i (f (g (p x))) = i (f (p (i (g (p x)))))
  rw [hp]

variable {I : Type v} [Fintype I] [DecidableEq I]
  {J : Type w} [Fintype J] [DecidableEq J]

theorem actualProjectiveEndTrace_independent
    (i₁ : M →ₗ[R] (I → R)) (p₁ : (I → R) →ₗ[R] M) (h₁ : p₁.comp i₁ = LinearMap.id)
    (i₂ : M →ₗ[R] (J → R)) (p₂ : (J → R) →ₗ[R] M) (h₂ : p₂.comp i₂ = LinearMap.id)
    (f : Module.End R M) :
    Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₁ p₁ f)) =
      Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₂ p₂ f)) := by
  let b₁ := Pi.basisFun R I
  let b₂ := Pi.basisFun R J
  let a : (J → R) →ₗ[R] (I → R) := i₁.comp (f.comp p₂)
  let b : (I → R) →ₗ[R] (J → R) := i₂.comp p₁
  have read₁ (x : M) : p₁ (i₁ x) = x := LinearMap.congr_fun h₁ x
  have read₂ (x : M) : p₂ (i₂ x) = x := LinearMap.congr_fun h₂ x
  have ab : actualEndSandwich i₁ p₁ f = a.comp b := by
    apply LinearMap.ext
    intro x
    change i₁ (f (p₁ x)) = i₁ (f (p₂ (i₂ (p₁ x))))
    rw [read₂]
  have ba : actualEndSandwich i₂ p₂ f = b.comp a := by
    apply LinearMap.ext
    intro x
    change i₂ (f (p₂ x)) = i₂ (p₁ (i₁ (f (p₂ x))))
    rw [read₁]
  change Matrix.trace (LinearMap.toMatrix b₁ b₁ (actualEndSandwich i₁ p₁ f)) =
    Matrix.trace (LinearMap.toMatrix b₂ b₂ (actualEndSandwich i₂ p₂ f))
  rw [ab, ba, LinearMap.toMatrix_comp b₁ b₂ b₁, LinearMap.toMatrix_comp b₂ b₁ b₂]
  exact Matrix.trace_mul_comm _ _

theorem actualEndTracePairingOfFreeRetract_independent
    (i₁ : M →ₗ[R] (I → R)) (p₁ : (I → R) →ₗ[R] M) (h₁ : p₁.comp i₁ = LinearMap.id)
    (i₂ : M →ₗ[R] (J → R)) (p₂ : (J → R) →ₗ[R] M) (h₂ : p₂.comp i₂ = LinearMap.id)
    (f g : Module.End R M) :
    actualEndTracePairingOfFreeRetract i₁ p₁ h₁ f g =
      actualEndTracePairingOfFreeRetract i₂ p₂ h₂ f g := by
  calc
    _ = Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₁ p₁ g) *
        actualFreeEndMatrixEquiv (actualEndSandwich i₁ p₁ f)) :=
      actualEndTracePairingOfFreeRetract_reads _ _ _ _ _
    _ = Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₁ p₁ (g * f))) := by
      rw [actualEndSandwich_mul i₁ p₁ h₁, map_mul]
    _ = Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₂ p₂ (g * f))) :=
      actualProjectiveEndTrace_independent i₁ p₁ h₁ i₂ p₂ h₂ (g * f)
    _ = Matrix.trace (actualFreeEndMatrixEquiv (actualEndSandwich i₂ p₂ g) *
        actualFreeEndMatrixEquiv (actualEndSandwich i₂ p₂ f)) := by
      rw [actualEndSandwich_mul i₂ p₂ h₂, map_mul]
    _ = _ := (actualEndTracePairingOfFreeRetract_reads _ _ _ _ _).symm

#print axioms actualEndSandwich_mul
#print axioms actualProjectiveEndTrace_independent
#print axioms actualEndTracePairingOfFreeRetract_independent
end HigherReconstruction.D5ActualAffine
end
