import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData
import HigherReconstruction.HR67SameFReducedTestOpenSections
import HigherReconstruction.HR67SameFReducedSpecOpenSections
import HigherReconstruction.HR67SameFReducedOpenSectionsLocal

/-! The glued scheme built from the original radical quotients is itself
reduced, in the same open-section sense used for the reduction universal
property. The affine cover is the actual reduced GlueData cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFReducedGluedSchemeChartCommRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFOriginalReducedClosedFibreGlued_isReduced :
    nativeSameFReducedTestOpenSections (nativeSameFOriginalReducedClosedFibreGlued f) := by
  intro U
  let C := nativeSameFOriginalReducedClosedFibreGluedOpenCover f
  apply nativeSameFReducedOpenSections_of_openCover C ?_ U
  intro a V
  let A := CommRingCat.of (NativeSameFReducedClosedFibreChartRing f (nativeSameFFiniteAffineOpen X a))
  letI : _root_.IsReduced A := nativeSameFReducedClosedFibreChart_isReduced f (nativeSameFFiniteAffineOpen X a)
  exact nativeSameFReducedSpec_openSections A V

#print axioms nativeSameFOriginalReducedClosedFibreGlued_isReduced
end HigherReconstruction.D5ActualAffine
end
