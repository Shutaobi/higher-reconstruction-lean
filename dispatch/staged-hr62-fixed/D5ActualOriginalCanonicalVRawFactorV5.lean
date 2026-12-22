import D5ActualOriginalCanonicalVRawPivotMap
import HROriginalKMRawAmbientFiveFactorGlobal

/-! The global projection to the literal original line, when restricted
to a named whole V pivot, equals the actual original affine coordinate
ring map on the chosen fixed frame. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
open W4Universal UniversalResidual RawProjectiveMixedSwitch
open HROriginalKMMarkedP1 HROriginalKMPrincipalRingScheme HROriginalRawAmbientFiveFactor
open HROriginalRawAmbientFiveFlip HROriginalKMOriginalRawAmbientOverPolynomial
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMIndependentOldRawAtlas
open HROriginalKMCompletedAffineOverIndependentOld
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance actualFactorRawAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance actualFactorOldDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))
local instance actualFactorRawFrameRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

def actualCanonicalVRawPivotCoefficients (r : Fin 5) :
    HROriginalWireBase.Raw K →+* EAt K r :=
  (actualCanonicalVRawPivotRead K r).comp
    ((rawOriginalQuotientRead K (actualCanonicalVRawFrame r)).comp (HROriginalKMRawOriginalBaseOverlap.originalRawAmbientBaseRead K))

def actualCanonicalVRawPivotSlot (r : Fin 5) (j : Option (Fin 4)) : EAt K r :=
  actualCanonicalVRawPivotRead K r
    (rawOriginalQuotientRead K (actualCanonicalVRawFrame r) (ambientMarkedSlot K j))

def actualCanonicalVRawPivotMark (r : Fin 5) (j : Option (Fin 4)) : Bool :=
  frameMarks (asOriginalRawProjectiveFrame (actualCanonicalVRawFrame r)) j

theorem actualCanonicalVRawPivot_originalLine (r : Fin 5) (j : Option (Fin 4)) :
    originalSixChartIntoIndependentOld K (some r) ≫ independentOldRawInAmbient K ≫ rawAmbientToLine K j =
      lineTestChart (actualCanonicalVRawPivotCoefficients K r) (actualCanonicalVRawPivotSlot K r j) ≫
        lineInclude (HROriginalWireBase.Raw K) (actualCanonicalVRawPivotMark r j) := by
  let a := actualCanonicalVRawFrame r
  let b := asOriginalRawProjectiveFrame a
  let q := rawOriginalQuotientRead K a
  let e := actualCanonicalVRawPivotRead K r
  rw [← Category.assoc, actualCanonicalVRawPivotMap_reads_originalAmbient,
    Category.assoc, originalRawFrameToGluedAmbient, Category.assoc, rawAmbientToLine_on_chart]
  change actualCanonicalVRawPivotArrow K r ≫ exactSpecMap q ≫ rawChartToLine K b j = _
  change exactSpecMap e ≫ exactSpecMap q ≫ rawChartToLine K b j = _
  simp only [rawChartToLine, lineTestFactor_natural, actualCanonicalVRawPivotCoefficients,
    actualCanonicalVRawPivotSlot, actualCanonicalVRawPivotMark]
  rfl

#print axioms actualCanonicalVRawPivot_originalLine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawFiveGenerators
end
