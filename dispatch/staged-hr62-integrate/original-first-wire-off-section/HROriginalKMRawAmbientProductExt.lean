import HROriginalKMRawAmbientProductExtChart
import HROriginalKMRawAmbientProductTestCover

/-! The five original projective-factor arrows are jointly monic on
arbitrary test schemes: the genuine inverse-image opens cover any
source, with chartwise uniqueness by the actual old chart iso. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
open HROriginalKMMarkedP1 HROriginalRawAmbientFiveFlip HROriginalKMOriginalRawAmbientGlue
universe u
variable (K : Type u) [Field K] [CharZero K] {X : Scheme.{u}}

theorem rawAmbientProduct_ext (m n : X ⟶ literalOriginalRawAmbient K)
    (h : ∀ j : P1Slot, m ≫ rawAmbientToLine K j = n ≫ rawAmbientToLine K j) : m = n := by
  let f : P1Slot → (X ⟶ markedP1 (HROriginalWireBase.Raw K)) := fun j => m ≫ rawAmbientToLine K j
  apply (productTestCover K f).hom_ext
  intro a
  change (productTestOpen K f a).ι ≫ m = (productTestOpen K f a).ι ≫ n
  apply rawAmbientProduct_ext_on_chart K a
  · rintro _ ⟨z, rfl⟩
    apply (rawAmbientToLine_productChart_exactRange K a (((productTestOpen K f a).ι ≫ m).base z)).mpr
    intro j
    rw [← Scheme.comp_base_apply, Category.assoc]
    exact productTestOpen_coord_range K f a j ⟨z, rfl⟩
  · intro j
    simp only [Category.assoc, h j]

#print axioms rawAmbientProduct_ext

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveFactor
