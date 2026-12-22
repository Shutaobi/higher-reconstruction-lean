import HigherReconstruction.HR67SameFReducedClosedFibreFaceLocalization
import HigherReconstruction.HR67SameFNativeFiniteAffineReindex
import D5ActualAtlasChartPrincipalBasis
import D5ActualAtlasFiniteIntersectionRingLocalization

/-! The reduced restriction along a genuine basic cut of the same
finite affine atlas is the localization at the actual reduced element.
Both old and reduced algebras are induced by their literal face maps. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFReducedFiniteBasicChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFFiniteReducedClosedFibreBasicOpen_localizes
    (i : Fin (nativeSameFFiniteAffineSize X)) (a : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let U := j.opensRange
    let W := nativeActualChartBasicOpen j a
    let h := nativeActualChartBasicOpen_le j a
    letI : Algebra (NativeSameFReducedClosedFibreChartRing f U)
        (NativeSameFReducedClosedFibreChartRing f W) :=
      (nativeSameFReducedClosedFibreFaceRead f U W h).toAlgebra
    IsLocalization.Away
      (nativeSameFReducedClosedFibreQuotient f U ((nativeActualChartRingIso j).inv a))
      (NativeSameFReducedClosedFibreChartRing f W) := by
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let U := j.opensRange
  let W := nativeActualChartBasicOpen j a
  let h : W ≤ U := nativeActualChartBasicOpen_le j a
  let t : chartRing U := (nativeActualChartRingIso j).inv a
  let dQ := nativeSameFReducedClosedFibreFaceRead f U W h
  letI : Algebra (NativeSameFReducedClosedFibreChartRing f U)
      (NativeSameFReducedClosedFibreChartRing f W) := dQ.toAlgebra
  have loc : IsLocalization
      ((Submonoid.powers t).map (nativeSameFReducedClosedFibreQuotient f U))
      (NativeSameFReducedClosedFibreChartRing f W) :=
    nativeSameFReducedClosedFibreFaceRead_isLocalization f U W h (Submonoid.powers t)
      (nativeActualPrincipalOpenRing_localizes j W a h (nativeActualChartBasicOpen_preimage j a))
  change IsLocalization.Away (nativeSameFReducedClosedFibreQuotient f U t)
    (NativeSameFReducedClosedFibreChartRing f W)
  simpa only [Submonoid.map_powers, IsLocalization.Away] using loc

#print axioms nativeSameFFiniteReducedClosedFibreBasicOpen_localizes
end HigherReconstruction.D5ActualAffine
end
