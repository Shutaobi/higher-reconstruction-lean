import HigherReconstruction.PaperJoins.Sec051OriginalGammaDualPointEvaluationAndOldMark
set_option autoImplicit false
noncomputable section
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

section Resolution
variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E] [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E) (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F) (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]

-- This final consumes only already tested application-level equalities and
-- the original pointwise fraction/mark read; no higher-order comparison
-- unification or new assertion about the geometric data.
set_option maxRecDepth 6500 in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
theorem originalIntrinsicOddGammaMarkedLaw51 :
    ActualGammaMarkedReadLaw51 (k:=k) (R:=R)
      (Z:=(Subalgebra.center R ((Standard.C R M).A k))) (B:=((Standard.C R M).A k))
      t j f g h1
      (originalOddIntoActualGammaDual51 s j f g hj h0 h1)
      (originalLiteralGeometricGammaMarkFn51 s) := by
  intro x d n e b hw
  let c : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 :=
    actualGammaClass51 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 d
  let y : Loc.H t ((Standard.C R M).A k) := Loc.layer t ((Standard.C R M).A k) n b
  let old : COS.H (full ((Standard.C R M).data k)) (-1) ≃ₗ[k]
      (Loc.H t ((Standard.C R M).A k) →ₗ[k] k) :=
    originalOddIntoLiteralH0Dual51 s
  let rd : H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 ≃ₗ[k]
      Loc.H t ((Standard.C R M).A k) :=
    originalLiteralIntrinsicH1Read51 (t:=t) j f g hj h0 h1
  let dual : COS.H (full ((Standard.C R M).data k)) (-1) ≃ₗ[k]
      (H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1 →ₗ[k] k) :=
    originalOddIntoActualGammaDual51 s j f g hj h0 h1
  let mark : COS.H (full ((Standard.C R M).data k)) (-1) → ℕ → ((Standard.C R M).A k) → k :=
    originalLiteralGeometricGammaMarkFn51 s
  have heval : dual x c = old x (rd c) :=
    originalIntrinsicGammaDualEvaluation51 s j f g hj h0 h1 x c
  have hread : rd c = y :=
    (originalIntrinsicH1ReadLaws51 (t:=t) j f g hj h0 h1).1 d n e b hw
  have hmark : old x y = mark x n b :=
    originalLiteralGammaOldMarkEvaluation51 s x n b
  change dual x c = mark x n b
  calc
    _ = old x (rd c) := heval
    _ = old x y := congrArg (fun z : Loc.H t ((Standard.C R M).A k) => old x z) hread
    _ = _ := hmark

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
abbrev originalIntrinsicOddGammaMark51 := originalIntrinsicOddGammaMarkedLaw51 s j f g hj h0 h1

#print axioms originalIntrinsicOddGammaMarkedLaw51
end Resolution
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
