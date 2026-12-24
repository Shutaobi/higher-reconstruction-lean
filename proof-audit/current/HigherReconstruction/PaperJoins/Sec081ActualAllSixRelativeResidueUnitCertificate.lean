import HigherReconstruction.PaperJoins.Sec081ActualFirstWireRelativeResidueTriangular
import HigherReconstruction.PaperJoins.Sec081ActualSixthFirstArcANonzero
import HigherReconstruction.PaperJoins.Sec081ActualFivePivotFirstArcBNonzero
import HROriginalKMOriginalArcSixthDomain
import Mathlib.RingTheory.Localization.FractionRing

/-! Relative residue local coefficient certificate on all six
original genuine first-arc charts. The sixth coefficient is a
regular invertible inverse to the same H read on the localization.
On each pivot the literal dU-dY' Jacobian divided by the same
nonzero Y' is one in the native polynomial fraction field, so
it comes from a unit of the actual chart ring. Both cancelled
first-wire denominators have their own genuine t=0 nonzero witness.
This is the algebraic input to hypersurface adjunction and proper
flat base change; it is not an assumed scheme crepancy predicate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular UniversalResidual
open HROriginalKMSixthArcPolynomial HROriginalKMPivotArcPolynomial HROriginalSecondChartOriginalSurface
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

private theorem actualRelativeFracSameCancel81 (R : Type u) [CommRing R] [IsDomain R]
    (f g : R) (h : f = g) (hn : g ≠ 0) :
    algebraMap R (FractionRing R) f / algebraMap R (FractionRing R) g = 1 := by
  rw [h]
  apply div_self
  intro he
  apply hn
  exact (IsFractionRing.injective R (FractionRing R)) (he.trans (map_zero _).symm)

variable (K : Type u) [Field K] [CharZero K] (c : K)

local instance actualResidueFinalSixthLocRing81 : CommRing (OriginalSixthArcPolynomialOpen K c) :=
  inferInstanceAs (CommRing (Localization.Away (originalSixthArcPuH K c)))

theorem originalActualSixthRelativeResidueInverseUnit81 :
    ∃ u : (OriginalSixthArcPolynomialOpen K c)ˣ,
      (↑u : OriginalSixthArcPolynomialOpen K c) *
        algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
          (1 + MvPolynomial.X false ^ 2 * MvPolynomial.X true) = 1 := by
  let h := originalActualSixthRelativeHUnitPolynomial81 K c
  exact ⟨h.unit⁻¹,Units.inv_mul_of_eq h.unit_spec⟩

omit [CharZero K] in
theorem originalActualPivotRelativeResidueInOwnFraction81 (r : Fin 5) :
    algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
        (actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
          (originalActualPivotRelativeYPrime81 K c r)) /
      algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
        (originalActualPivotRelativeYPrime81 K c r) = 1 :=
  actualRelativeFracSameCancel81 (OriginalArcSmoothPolynomial K)
    (actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
      (originalActualPivotRelativeYPrime81 K c r))
    (originalActualPivotRelativeYPrime81 K c r)
    (originalActualFivePivotRelativeResidueCoefficient81 K c r)
    (originalActualPivotYPrime_ne_zero81 K c r)

omit [CharZero K] in
theorem originalActualPivotRelativeResidueUnitFromNativeRing81 (r : Fin 5) :
    ∃ v : (OriginalArcSmoothPolynomial K)ˣ,
      algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
        (↑v : OriginalArcSmoothPolynomial K) =
      algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
          (actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
            (originalActualPivotRelativeYPrime81 K c r)) /
        algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
          (originalActualPivotRelativeYPrime81 K c r) := by
  refine ⟨1,?_⟩
  change algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
    1 = _
  rw [map_one,originalActualPivotRelativeResidueInOwnFraction81]

theorem originalActualAllSixRelativeResidueArithmeticCertificate81 :
    actualSixthOldTzeroRead81 K c (oldUPrincipalRead K (oldUA K)) = -(2 : K) ∧
    (∃ u : (OriginalSixthArcPolynomialOpen K c)ˣ,
      (↑u : OriginalSixthArcPolynomialOpen K c) *
        algebraMap (OriginalSixthArcPolynomial K) (OriginalSixthArcPolynomialOpen K c)
          (1 + MvPolynomial.X false ^ 2 * MvPolynomial.X true) = 1) ∧
    ∀ r : Fin 5, actualPivotOldVTzeroRead81 K c r (originalOldVB K) = -1 ∧
      ∃ v : (OriginalArcSmoothPolynomial K)ˣ,
        algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
          (↑v : OriginalArcSmoothPolynomial K) =
        algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
            (actualRelativeMinor81 K (originalActualPivotRelativeU81 K c r)
              (originalActualPivotRelativeYPrime81 K c r)) /
          algebraMap (OriginalArcSmoothPolynomial K) (FractionRing (OriginalArcSmoothPolynomial K))
            (originalActualPivotRelativeYPrime81 K c r) := by
  refine ⟨originalActualSixthOldTzeroA81 K c,originalActualSixthRelativeResidueInverseUnit81 K c,?_⟩
  intro r
  exact ⟨originalActualPivotOldVTzeroB81 K c r, originalActualPivotRelativeResidueUnitFromNativeRing81 K c r⟩

#print axioms originalActualSixthRelativeResidueInverseUnit81
#print axioms originalActualPivotRelativeResidueInOwnFraction81
#print axioms originalActualPivotRelativeResidueUnitFromNativeRing81
#print axioms originalActualAllSixRelativeResidueArithmeticCertificate81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
