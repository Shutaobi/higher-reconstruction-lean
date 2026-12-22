import HROriginalKMRawAmbientProductExt
import HROriginalKMRawAmbientProductTestPatch

/-! Genuine relative product universal property of precisely the old
before-wire 32-frame ambient and its five relative projective-line
projections over the exact polynomial base. All test schemes are
allowed: the local polynomial lifts are glued on their actual overlaps,
and attested unique by their ordinary scheme arrows. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOverPolynomial
universe u
variable (K : Type u) [Field K] {X : Scheme.{u}}
variable (p : X ⟶ lineBase (HROriginalWireBase.Raw K))
variable (f : P1Slot → (X ⟶ markedP1 (HROriginalWireBase.Raw K)))
variable (hover : ∀ j, f j ≫ lineToBase (HROriginalWireBase.Raw K) = p)

include hover in
private theorem rawAmbientProductPatch_compatible (a b : (productTestCover K f).I₀) :
    pullback.fst ((productTestCover K f).f a) ((productTestCover K f).f b) ≫ rawAmbientProductPatch K p f a =
      pullback.snd ((productTestCover K f).f a) ((productTestCover K f).f b) ≫ rawAmbientProductPatch K p f b := by
  apply rawAmbientProduct_ext K
  intro j
  rw [Category.assoc, Category.assoc, rawAmbientProductPatch_factor K p f hover,
    rawAmbientProductPatch_factor K p f hover, ← Category.assoc, ← Category.assoc]
  exact congrArg (fun a => a ≫ f j)
    (pullback.condition (f := (productTestCover K f).f a) (g := (productTestCover K f).f b))

def rawAmbientProductLift : X ⟶ literalOriginalRawAmbient K :=
  (productTestCover K f).glueMorphisms (rawAmbientProductPatch K p f)
    (rawAmbientProductPatch_compatible K p f hover)

theorem rawAmbientProductLift_factor (j : P1Slot) :
    rawAmbientProductLift K p f hover ≫ rawAmbientToLine K j = f j := by
  apply (productTestCover K f).hom_ext
  intro a
  have h := (productTestCover K f).ι_glueMorphisms (rawAmbientProductPatch K p f)
    (rawAmbientProductPatch_compatible K p f hover) a
  rw [← Category.assoc]
  change (((productTestCover K f).f a) ≫ (productTestCover K f).glueMorphisms (rawAmbientProductPatch K p f)
    (rawAmbientProductPatch_compatible K p f hover)) ≫ rawAmbientToLine K j = _
  rw [h]
  exact rawAmbientProductPatch_factor K p f hover a j

theorem rawAmbientProductLift_base :
    rawAmbientProductLift K p f hover ≫ originalRawAmbientToPolynomial K = p := by
  rw [← rawAmbientToLine_over_polynomial K none, ← Category.assoc, rawAmbientProductLift_factor, hover none]

include hover in
theorem literalOriginalRawAmbient_is_relativeProduct :
    ∃! g : X ⟶ literalOriginalRawAmbient K,
      g ≫ originalRawAmbientToPolynomial K = p ∧
        ∀ j : P1Slot, g ≫ rawAmbientToLine K j = f j := by
  refine ⟨rawAmbientProductLift K p f hover,
    ⟨rawAmbientProductLift_base K p f hover, rawAmbientProductLift_factor K p f hover⟩, ?_⟩
  intro g hg
  apply rawAmbientProduct_ext K
  intro j
  exact (hg.2 j).trans (rawAmbientProductLift_factor K p f hover j).symm

#print axioms rawAmbientProductLift_factor
#print axioms rawAmbientProductLift_base
#print axioms literalOriginalRawAmbient_is_relativeProduct

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
