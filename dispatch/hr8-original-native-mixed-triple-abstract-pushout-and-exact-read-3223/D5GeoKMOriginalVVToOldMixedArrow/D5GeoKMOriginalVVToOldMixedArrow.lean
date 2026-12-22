import D5GeoKMOriginalVVToOldMixed

/-! Typed categorical lift of the checked original same-Surface
comparison. No native completed chart occurs in this micro leaf. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
open CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry
open HROriginalFirstUWireSide HROriginalKMSixChartSurfaceRingDiagram HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalCompletedChartPushoutOverWire
universe u
variable {K : Type u} [Field K] [CharZero K]
variable (K) (r s : Fin 5)

open W4Universal
def originalVVToOldMixedArrow :
    originalSixPairRing K (some r) (some s) ⟶ CommRingCat.of (OldVDenseU K) :=
  CommRingCat.ofHom (originalVVToOldMixed K r s)

theorem originalVVToOldMixedArrow_over :
    CommRingCat.ofHom (originalSixSurfacePair K (some r) (some s)) ≫ originalVVToOldMixedArrow K r s =
      CommRingCat.ofHom (originalMixedOldCommonSurfaceArrow (K := K)) :=
  CommRingCat.hom_ext (originalVVToOldMixed_over K r s)

#print axioms originalVVToOldMixedArrow_over
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalFirstVWireSide
