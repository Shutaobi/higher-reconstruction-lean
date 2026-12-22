import HROriginalKMOriginalArcSmoothCharts
import HROriginalKMRegularRingSemantics

/-! Actual original pre-completion chart regularity under explicit standard
inputs, with the arc base literally K[[t]]. 032C and 0AFS give regularity
of the whole formal disk. A two-variable polynomial ring and any principal
localization are standard smooth (00T7); 07NF gives regularity, invariant
under the displayed ordinary ring isomorphism. We do not assume a regular
chart or replacement scalar. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
open GenericDoubleRoot Weyl Singular
open HROriginalKMPivotArcPolynomial HROriginalKMSixthArcPolynomial
open HROriginalKMSixArcPairPrincipal HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalArcChartCompletedRings
open HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

/-- Stacks 032C and 0AFS, applied to the actual one-parameter disk. -/
def FormalDiskRegular_032C_0AFS : Prop :=
  ∀ (K : Type u) [Field K], RegularRing (Base K)

/-- Stacks 00T7(1),(4) and 07NF, with regularity preserved by ring
isomorphism. These are exactly a polynomial ring in two variables and
its localization at one element, not an assumption on any named chart. -/
def TwoPolynomialChartsRegular_00T7_07NF : Prop :=
  ∀ (D A : Type u) [CommRing D] [CommRing A], RegularRing D →
    ((A ≃+* MvPolynomial Bool D) → RegularRing A) ∧
    (∀ s : MvPolynomial Bool D, (A ≃+* Localization.Away s) → RegularRing A)

variable (K : Type u) [Field K] [CharZero K] (c : K)

theorem actualNamedSixArcChart_regular_of_namedInputs
    (disk : FormalDiskRegular_032C_0AFS.{u})
    (poly : TwoPolynomialChartsRegular_00T7_07NF.{u}) (a : Option (Fin 5)) :
    RegularRing (firstArcTensor c (originalSixSurfaceWhole K a)) := by
  have hD : RegularRing (Base K) := disk K
  cases a with
  | none =>
      change RegularRing (firstArcTensor c (originalSixthSurfaceScalar K))
      exact (poly (Base K) _ hD).2 (originalSixthArcPuH K c)
        (originalArcSixthPolynomialEquiv K c)
  | some r =>
      change RegularRing (firstArcTensor c (originalPivotSurfaceScalar K r))
      exact (poly (Base K) _ hD).1 (originalArcPivotPolynomialEquiv K c r)

#print axioms actualNamedSixArcChart_regular_of_namedInputs
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMArcSmoothCharts
