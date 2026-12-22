import HigherReconstruction.HR67SameFNativeFiniteAffineReindex
import HigherReconstruction.HR67SameFClosedFibreAffineChartReduction
import HigherReconstruction.HR67SameFClosedFibreResidueOverlap
import D5ActualAtlasChartPrincipalBasis
import D5ActualAtlasFiniteIntersectionRingLocalization
import Mathlib.RingTheory.Localization.Ideal

/-! The localization equality on an actual basic subopen of the
same native finite affine chart. The chart comes from the original
finite subcover, and the algebra map is the original sheaf restriction.
There is no assumed localization witness in the statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

local instance nativeSameFClosedFibreBasicChartCommRing (U : X.Opens) : CommRing (chartRing U) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op U)))

theorem nativeSameFFiniteClosedFibreRadicalIdeal_basicOpen_eq
    (i : Fin (nativeSameFFiniteAffineSize X)) (a : nativeSameFFiniteAffineRing X i) :
    let j := nativeSameFFiniteAffineOldIncl X i
    letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
    let W := nativeActualChartBasicOpen j a
    ((nativeSameFClosedFibreChartIdeal f j.opensRange).radical).map
        (X.presheaf.map (homOfLE (nativeActualChartBasicOpen_le j a)).op).hom =
      (nativeSameFClosedFibreChartIdeal f W).radical := by
  let j := nativeSameFFiniteAffineOldIncl X i
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X i
  let U := j.opensRange
  let W := nativeActualChartBasicOpen j a
  let h : W ≤ U := nativeActualChartBasicOpen_le j a
  let d : Γ(X, U) →+* Γ(X, W) := (X.presheaf.map (homOfLE h).op).hom
  letI : Algebra (Γ(X, U)) (Γ(X, W)) := d.toAlgebra
  let t : Γ(X, U) := (nativeActualChartRingIso j).inv a
  letI : IsLocalization.Away t (Γ(X, W)) :=
    nativeActualPrincipalOpenRing_localizes j W a h (nativeActualChartBasicOpen_preimage j a)
  let J : Ideal (Γ(X, U)) := nativeSameFClosedFibreChartIdeal f U
  have hrad : J.radical.map d = (J.map d).radical :=
    IsLocalization.map_radical (Submonoid.powers t) (Γ(X, W)) J
  change J.radical.map d = (nativeSameFClosedFibreChartIdeal f W).radical
  exact hrad.trans (congrArg (fun I : Ideal (Γ(X, W)) => I.radical)
    (nativeSameFClosedFibreResidueIdeal_restrict f U W h))

#print axioms nativeSameFFiniteClosedFibreRadicalIdeal_basicOpen_eq
end HigherReconstruction.D5ActualAffine
end
