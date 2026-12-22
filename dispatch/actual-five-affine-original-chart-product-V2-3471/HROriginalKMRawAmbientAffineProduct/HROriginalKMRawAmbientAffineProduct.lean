import HROriginalKMRawAmbientFiveFactorPair
import HROriginalKMMarkedAffineProductUP

/-! The affine part of the product recognition: the exact old original
before-wire ambient chart is isomorphic to the freely polynomial
five-factor affine chart with the identical base and five ratio reads. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalKMMarkedAffineProduct HROriginalKMPrincipalRingScheme
open HROriginalRawAmbientFiveFlip HROriginalRawAmbientFiveEquiv
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMRawOriginalBaseOverlap
universe u
variable (K : Type u) [Field K]
local instance rawFreeProductRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

abbrev P1Slot := Option (Fin 4)

def rawAmbientAffineProductIso :
    rawAmbientAffineSpec K ≅ markedAffine (HROriginalWireBase.Raw K) P1Slot :=
  exactSpecRingEquiv (originalRawAmbientMarkedFiveEquiv K)

theorem rawAmbientAffineProductIso_toFactor (j : P1Slot) :
    (rawAmbientAffineProductIso K).hom ≫ markedAffineFactor (HROriginalWireBase.Raw K) P1Slot j =
      lineTestChart (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) := by
  let e := originalRawAmbientMarkedFiveEquiv K
  have h : e.toRingHom.comp (markedAffineFactorRead (HROriginalWireBase.Raw K) P1Slot j) =
      lineRead (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change e (lineRead MvPolynomial.C (MvPolynomial.X j) (MvPolynomial.C t)) =
        lineRead (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) (MvPolynomial.C t)
      rw [lineRead_C, lineRead_C]
      exact originalRawAmbientMarkedFive_base K t
    · intro t
      cases t
      change e (lineRead MvPolynomial.C (MvPolynomial.X j) (lineX (HROriginalWireBase.Raw K))) =
        lineRead (originalRawAmbientBaseRead K) (ambientMarkedSlot K j) (lineX (HROriginalWireBase.Raw K))
      rw [lineRead_x, lineRead_x]
      exact ambientMarkedSlot_reads K j
  change exactSpecMap e.toRingHom ≫ exactSpecMap (markedAffineFactorRead (HROriginalWireBase.Raw K) P1Slot j) =
    exactSpecMap (lineRead (originalRawAmbientBaseRead K) (ambientMarkedSlot K j))
  simp only [exactSpecMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]

theorem rawAmbientAffineProductIso_toBase :
    (rawAmbientAffineProductIso K).hom ≫ markedAffineToBase (HROriginalWireBase.Raw K) P1Slot =
      originalRawAmbientChartToPolynomial K := by
  calc
    _ = (rawAmbientAffineProductIso K).hom ≫
          (markedAffineFactor (HROriginalWireBase.Raw K) P1Slot none ≫
            lineAffineToBase (HROriginalWireBase.Raw K)) := by
      rw [markedAffineFactor_over_base]
    _ = lineTestChart (originalRawAmbientBaseRead K) (ambientMarkedSlot K none) ≫
          lineAffineToBase (HROriginalWireBase.Raw K) := by
      rw [← Category.assoc, rawAmbientAffineProductIso_toFactor]
    _ = _ := lineTestChart_toBase (originalRawAmbientBaseRead K) (ambientMarkedSlot K none)

theorem rawAmbientAffineProductIso_invToChart (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    (rawAmbientAffineProductIso K).inv ≫ rawChartToLine K a j =
      markedAffineFactor (HROriginalWireBase.Raw K) P1Slot j ≫
        lineInclude (HROriginalWireBase.Raw K) (frameMarks a j) := by
  calc
    _ = ((rawAmbientAffineProductIso K).inv ≫ (rawAmbientAffineProductIso K).hom) ≫
          (markedAffineFactor (HROriginalWireBase.Raw K) P1Slot j ≫
            lineInclude (HROriginalWireBase.Raw K) (frameMarks a j)) := by
      rw [rawChartToLine, ← rawAmbientAffineProductIso_toFactor]
      simp only [Category.assoc]
    _ = _ := by rw [Iso.inv_hom_id, Category.id_comp]

theorem rawAmbientAffineProductIso_invToBase :
    (rawAmbientAffineProductIso K).inv ≫ originalRawAmbientChartToPolynomial K =
      markedAffineToBase (HROriginalWireBase.Raw K) P1Slot := by
  rw [← rawAmbientAffineProductIso_toBase, Iso.inv_hom_id_assoc]

#print axioms rawAmbientAffineProductIso_toBase
#print axioms rawAmbientAffineProductIso_toFactor
#print axioms rawAmbientAffineProductIso_invToChart
#print axioms rawAmbientAffineProductIso_invToBase

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
