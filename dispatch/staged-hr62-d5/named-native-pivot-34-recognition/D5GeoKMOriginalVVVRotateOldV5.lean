import D5GeoKMOriginalVVVRotateOldValue
import D5GeoKMOriginalVVVOldCategoryCycle

/-! The genuine original Wire scalar in the triple comparison is
promoted to a categorical morphism equation from the proved values. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open W4Universal UniversalResidual HROriginalSecondChartOriginalSurface
open OriginalRatioAmbient OriginalRatioAmbient.HROriginalSecondPivotBands OriginalRatioAmbient.HROriginalSecondVAtlasRawTriple
universe u
variable (K : Type u) [Field K] [CharZero K] (r s t : Fin 5)

def originalVVVSurfaceArrow :
    CommRingCat.of (HROriginalWireBase.Surface K) ⟶ CommRingCat.of (SwitchedPivot K r (tripleBand r s t)) :=
  CommRingCat.ofHom (originalVVVSurface K r s t)

theorem originalVVVRotate_over_cat :
    originalVVVSurfaceArrow K s t r ≫ CommRingCat.ofHom (rawCycleRing K r s t) =
      originalVVVSurfaceArrow K r s t :=
  CommRingCat.hom_ext (RingHom.ext (originalVVVRotate_over_value K r s t))

#print axioms originalVVVRotate_over_cat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
