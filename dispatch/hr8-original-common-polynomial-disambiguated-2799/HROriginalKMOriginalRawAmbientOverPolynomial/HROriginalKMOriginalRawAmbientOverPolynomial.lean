import HROriginalKMOriginalRawAmbientExactSwitch
import HROriginalKMRawOriginalBaseOverlap

/-! Each genuine raw ambient chart and transition reads the same
unquotiented original contraction polynomial base. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial

open W4Universal UniversalResidual RawProjectiveMixedSwitch HROriginalWireBase HROriginalKMRawOriginalBaseOverlap
open HROriginalKMPrincipalRingScheme HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientRefinement
open HROriginalKMOriginalRawAmbientExactSwitch
universe u
variable (K : Type u) [Field K]

local instance rawAmbientBaseWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)
local instance rawAmbientBaseFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance rawAmbientBaseResidualRing (J : Finset (Fin 4)) : CommRing (WholeRawResidualAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstUProduct K) J))
local instance rawAmbientBaseMixedRing (J : Finset (Fin 4)) : CommRing (ActualRawMixedFrameAmbient K J) :=
  inferInstanceAs (CommRing (Local (FirstRawProjectiveReciprocal K) J))

abbrev originalRawContractionPolynomialSpec : Scheme.{u} := Spec (CommRingCat.of (Raw K))

def originalRawAmbientChartToPolynomial : rawAmbientAffineSpec K ⟶ originalRawContractionPolynomialSpec K :=
  exactSpecMap (originalRawAmbientBaseRead K)

def originalWireSurfaceToPolynomial :
    Spec (CommRingCat.of (HROriginalWireBase.Surface K)) ⟶ originalRawContractionPolynomialSpec K :=
  exactSpecMap (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

private theorem rawAmbientResidualFst_over_poly (J : Finset (Fin 4)) :
    rawAmbientResidualFst K J ≫ originalRawAmbientChartToPolynomial K =
      exactSpecMap (originalRawResidualBaseRead K J) := by
  simp only [rawAmbientResidualFst, originalRawAmbientChartToPolynomial, originalRawResidualBaseRead, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

private theorem rawAmbientMixedFst_over_poly (J : Finset (Fin 4)) :
    rawAmbientMixedFst K J ≫ originalRawAmbientChartToPolynomial K =
      exactSpecMap (originalRawMixedBaseRead K J) := by
  rw [rawAmbientMixedFst, Category.assoc, rawAmbientResidualFst_over_poly]
  simp only [rawAmbientMixedToResidual, originalRawMixedBaseRead, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem originalRawAmbientExactSwitch_over_poly (a b : RawOriginalProjectiveFrame) (J : Finset (Fin 4)) (e : Bool) :
    rawAmbientExactSwitch K a b J e ≫ rawAmbientExactIncl K J e ≫ originalRawAmbientChartToPolynomial K =
      rawAmbientExactIncl K J e ≫ originalRawAmbientChartToPolynomial K := by
  cases e
  · change exactSpecMap (partialSwitch (FirstUProduct K) J (originalVFrameDiff b.residual a.residual)) ≫
      rawAmbientResidualFst K J ≫ originalRawAmbientChartToPolynomial K =
        rawAmbientResidualFst K J ≫ originalRawAmbientChartToPolynomial K
    rw [rawAmbientResidualFst_over_poly]
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalRawResidualBaseRead_fixed]
  · change exactSpecMap (actualRawProjectiveFrameTransition K b a J) ≫
      rawAmbientMixedFst K J ≫ originalRawAmbientChartToPolynomial K =
        rawAmbientMixedFst K J ≫ originalRawAmbientChartToPolynomial K
    rw [rawAmbientMixedFst_over_poly]
    simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, originalRawMixedBaseRead_fixed]

#print axioms originalRawAmbientExactSwitch_over_poly
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientOverPolynomial
