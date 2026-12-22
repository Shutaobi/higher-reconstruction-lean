import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairWindowOpen
import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecCancel

/-! The same reduced windows cover the actual V_ab, not just its
ordinary pair. The checked ordinary projection is injective on points
by the left-open projection and the literal vertex reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

local instance nativeSameFReducedPairCoverChartCommRing (V : X.Opens) : CommRing (chartRing V) :=
  inferInstanceAs (CommRing (X.presheaf.obj (op V)))

theorem nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_base_injective :
    Function.Injective (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b).base := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let V := nativeSameFOriginalLeftReducedClosedFibrePair f a b
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let p := newPairLeft D a b
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a
  letI : IsOpenImmersion l := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  have hr : Function.Injective r.base :=
    nativeSameFClosedFibreChartReductionSpec_base_injective f (nativeSameFFiniteAffineOpen X a)
  have h : l ≫ r = q ≫ p := (nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a b).w
  have hx (x : V) : r.base (l.base x) = p.base (q.base x) := by
    simpa only [Scheme.comp_base_apply] using congrArg (fun k : V ⟶ D.chart a => k.base x) h
  change Function.Injective q.base
  intro x y hxy
  have hq : p.base (q.base x) = p.base (q.base y) :=
    congrArg (fun z : newPair D a b => p.base z) hxy
  exact l.isOpenEmbedding.injective (hr ((hx x).trans (hq.trans (hx y).symm)))

theorem nativeSameFOriginalLeftReducedClosedFibrePair_window_cover
    (x : nativeSameFOriginalLeftReducedClosedFibrePair f a b) :
    ∃ t : nativeSameFFiniteOldPairBasicIndex X a b,
      ∃ y : Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
          (nativeSameFFiniteOldPairBasicOpen X a b t))),
        (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t).base y = x := by
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  obtain ⟨t, y, hy⟩ := nativeSameFOriginalReducedClosedFibreBasicWindows_cover f a b (q.base x)
  let m := nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b t
  have hm : m ≫ q = nativeSameFOriginalReducedClosedFibreBasicIndex_toPair f a b t :=
    nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_toOrdinary f a b t
  have hxy : (m ≫ q).base y = q.base x := by
    rw [hm]
    exact hy
  refine ⟨t, y, nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_base_injective f a b ?_⟩
  simpa only [Scheme.comp_base_apply] using hxy

def nativeSameFOriginalLeftReducedClosedFibrePairOpenCover :
    Scheme.OpenCover.{u} (nativeSameFOriginalLeftReducedClosedFibrePair f a b) :=
  Scheme.Cover.mkOfCovers (nativeSameFFiniteOldPairBasicIndex X a b)
    (fun t => Spec (CommRingCat.of (NativeSameFReducedClosedFibreChartRing f
      (nativeSameFFiniteOldPairBasicOpen X a b t))))
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_window_cover f a b)
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_open f a b)

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_base_injective
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_window_cover
#print axioms nativeSameFOriginalLeftReducedClosedFibrePairOpenCover
end HigherReconstruction.D5ActualAffine
end
