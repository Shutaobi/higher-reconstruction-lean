import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibreTripleProjectionCartesian
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedChartsCartesian

/-! The original reduced triple is the actual base change of the
ordinary triple along the same global reduction. Its arrow to the
ordinary triple and its face projections are the existing ones;
there is no assertion about derived Čech or an arbitrary cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange :
    IsPullback
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)
      (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c)
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f)
      (newTripleZero (nativeSameFOriginalClosedFibreAtlasData f) a b c ≫
        nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a) := by
  let P := (nativeSameFOriginalLeftReducedClosedFibreTriple_projectionSquares f a b c).1
  let Q := nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a b
  let V := nativeSameFOriginalReducedClosedFibreGluedChart_isPullback f a
  exact (P.paste_horiz Q).paste_horiz V

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange_snd :
    let D := nativeSameFOriginalClosedFibreAtlasData f
    IsPullback
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a c) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)
      (nativeSameFOriginalLeftReducedClosedFibreTriple_toOrdinary f a b c)
      (nativeSameFOriginalReducedClosedFibreGluedToOrdinary f)
      ((pullback.snd (newPairLeft D a b) (newPairLeft D a c) ≫ newPairLeft D a c) ≫
        nativeBaseChangeChartIncl D a) := by
  let P := (nativeSameFOriginalLeftReducedClosedFibreTriple_projectionSquares f a b c).2
  let Q := nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a c
  let V := nativeSameFOriginalReducedClosedFibreGluedChart_isPullback f a
  exact (P.paste_horiz Q).paste_horiz V

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_baseChange_snd
end HigherReconstruction.D5ActualAffine
end
