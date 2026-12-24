import HigherReconstruction.PaperJoins.Sec051OriginalLiteralGammaReadLawsAndAction
set_option autoImplicit false
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u

/-- Application-level equality instead of typechecking two nested structures
of linear equivalences in the actual H0. -/
def GammaDualEvaluationLaw51 {k H X Y : Type u} [Field k]
    [AddCommGroup H] [Module k H] [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
    (dual : H ≃ₗ[k] (X →ₗ[k] k)) (old : H ≃ₗ[k] (Y →ₗ[k] k)) (read : X ≃ₗ[k] Y) : Prop :=
  ∀ (x : H) (z : X), dual x z = old x (read z)

variable {k R Z B H E F G : Type u} [Field k] [CommRing R] [CommRing Z] [Algebra k R] [Algebra R Z]
    [AddCommGroup B] [Module R B] [Module Z B] [IsScalarTower R Z B]
    [AddCommGroup H] [Module k H]
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (t : R) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (h1 : LinearMap.ker g=LinearMap.range f)
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

/-- Mark of the SAME old physical coefficient, at the literal fraction. -/
def GammaOldMarkEvaluation51 (old : H ≃ₗ[k] (Loc.H t B →ₗ[k] k))
    (mark : H → ℕ → B → k) : Prop :=
  ∀ (x : H) (n : ℕ) (b : B), old x (Loc.layer t B n b) = mark x n b

end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {t : R} {P : Pack k ((Standard.C R M).A k)}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51
variable (s : OriginalMCMCoefficientStatement51 k R M P t)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
/-- The actual geometric marked scalar, not a newly chosen calibration. -/
def originalLiteralGeometricGammaMarkFn51 :
    COS.H (full ((Standard.C R M).data k)) (-1) → ℕ → ((Standard.C R M).A k) → k :=
  fun x n b => Omega.unwrap (s.geometric.e x) (Parameter.slot (k:=k) n (P.chart.q b))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
omit [IsNoetherianRing R] [Module.Finite R M] in
theorem originalLiteralGammaOldMarkEvaluation51 :
    GammaOldMarkEvaluation51 t (originalOddIntoLiteralH0Dual51 s)
      (originalLiteralGeometricGammaMarkFn51 s) := by
  intro x n b
  exact originalLiteralH0Dual_mark51 s x n b

section Resolution
variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E] [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E) (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F) (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
theorem originalIntrinsicGammaDualEvaluation51 :
    GammaDualEvaluationLaw51
      (originalOddIntoActualGammaDual51 s j f g hj h0 h1)
      (originalOddIntoLiteralH0Dual51 s)
      (originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1) := by
  intro x z
  rfl

#print axioms originalIntrinsicGammaDualEvaluation51
#print axioms originalLiteralGammaOldMarkEvaluation51
end Resolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
