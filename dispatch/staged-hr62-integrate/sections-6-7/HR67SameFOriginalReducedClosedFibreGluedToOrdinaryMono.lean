import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedChartsCartesian
import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecCancel

/-! The comparison with the very same ordinary F is monic.
Pull the actual ordinary affine cover back along the common composite;
on each of those opens use the proved comparison cartesian square
and cancel the literal affine reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

theorem nativeSameFOriginalReducedClosedFibreGluedToOrdinary_mono :
    Mono (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f) := by
  let G := nativeSameFOriginalReducedClosedFibreGlued f
  let i : G ⟶ nativeSameFOriginalClosedFibre f :=
    nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  let C := nativeSameFOriginalClosedFibreOpenCover f
  change Mono i
  constructor
  intro Y g h eq
  let T : Scheme.OpenCover.{0} Y := C.pullback₁ (g ≫ i)
  apply T.hom_ext
  intro a
  let u := T.f a
  let z := C.pullbackHom (g ≫ i) a
  let o := nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a
  let v := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a
  have hu : u ≫ (g ≫ i) = z ≫ o := (C.pullbackHom_map (g ≫ i) a).symm
  have hg : (u ≫ g) ≫ i = z ≫ o := (Category.assoc _ _ _).trans hu
  have hh : (u ≫ h) ≫ i = z ≫ o := by rw [Category.assoc, ← eq, hu]
  have H : IsPullback v r i o := nativeSameFOriginalReducedClosedFibreGluedChart_isPullback f a
  let m := H.lift (u ≫ g) z hg
  let n := H.lift (u ≫ h) z hh
  have hm : m ≫ r = z := H.lift_snd _ _ _
  have hn : n ≫ r = z := H.lift_snd _ _ _
  letI : Mono r := nativeSameFClosedFibreChartReductionSpec_mono f (nativeSameFFiniteAffineOpen X a)
  have hmn : m = n := (cancel_mono r).mp (hm.trans hn.symm)
  calc
    u ≫ g = m ≫ v := (H.lift_fst _ _ _).symm
    _ = n ≫ v := congrArg (fun k => k ≫ v) hmn
    _ = u ≫ h := H.lift_fst _ _ _

#print axioms nativeSameFOriginalReducedClosedFibreGluedToOrdinary_mono
end HigherReconstruction.D5ActualAffine
end
