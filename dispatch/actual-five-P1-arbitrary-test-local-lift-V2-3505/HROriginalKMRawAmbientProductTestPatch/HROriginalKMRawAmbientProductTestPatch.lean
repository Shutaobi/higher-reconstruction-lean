import HROriginalKMRawAmbientProductTestCover
import HROriginalKMRawAmbientFiveFactorGlobal

/-! Actual simultaneous local lift on a test-scheme five-chart block.
The affine lift is transferred by the established same-original
five-ratio iso and all five structure maps read the given test maps. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalKMMarkedAffineProduct HROriginalRawAmbientFiveFlip
open HROriginalKMOriginalRawAmbientGlue
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}}
variable (p : X ⟶ lineBase (HROriginalWireBase.Raw K))
variable (f : P1Slot → (X ⟶ markedP1 (HROriginalWireBase.Raw K)))
variable (hover : ∀ j, f j ≫ lineToBase (HROriginalWireBase.Raw K) = p)

include hover in
theorem productTestCoord_toBase (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    productTestCoord K f a j ≫ lineAffineToBase (HROriginalWireBase.Raw K) = (productTestOpen K f a).ι ≫ p := by
  rw [← lineInclude_toBase (HROriginalWireBase.Raw K) (frameMarks a j),
    ← Category.assoc, productTestCoord_reads, Category.assoc, hover j]

def rawAmbientProductPatch (a : RawOriginalProjectiveFrame) :
    (productTestOpen K f a : Scheme.{u}) ⟶ literalOriginalRawAmbient K :=
  markedAffineLift ((productTestOpen K f a).ι ≫ p) (productTestCoord K f a) ≫
    (rawAmbientAffineProductIso K).inv ≫ literalOriginalRawAmbientIncl K a

include hover in
theorem rawAmbientProductPatch_factor (a : RawOriginalProjectiveFrame) (j : P1Slot) :
    rawAmbientProductPatch K p f a ≫ rawAmbientToLine K j = (productTestOpen K f a).ι ≫ f j := by
  rw [rawAmbientProductPatch, Category.assoc, Category.assoc, rawAmbientToLine_on_chart,
    rawAmbientAffineProductIso_invToChart, ← Category.assoc,
    markedAffineLift_factor _ _ (productTestCoord_toBase K p f hover a), productTestCoord_reads]

#print axioms productTestCoord_toBase
#print axioms rawAmbientProductPatch_factor

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
