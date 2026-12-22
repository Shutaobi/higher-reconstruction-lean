import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData
import HigherReconstruction.HR67SameFOriginalReducedClosedFibreTripleRotateAtVertex

/-! Postcompose the two reads of the actual cyclic correction with the
actual chart inclusion. The only gluing assertion used here is the
literal pair square of the existing glued reduced fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

private theorem nativeSameFOriginalLeftReducedClosedFibreTriple_postVertex
    (q : nativeSameFOriginalLeftReducedClosedFibreTriple f b c a ⟶
      nativeSameFOriginalReducedClosedFibrePairVertex f b)
    (h : nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫ q =
      nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_right f a b) :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      (q ≫ nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) =
    (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f a := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let r := nativeSameFOriginalLeftReducedClosedFibrePair_right f a b
  let ja := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let jb := nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  have hv : t ≫ q = u ≫ r := h
  have hw : l ≫ ja = r ≫ jb :=
    (nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback f a b).w
  change t ≫ (q ≫ jb) = (u ≫ l) ≫ ja
  calc
    _ = (t ≫ q) ≫ jb := (Category.assoc t q jb).symm
    _ = (u ≫ r) ≫ jb := congrArg (fun k => k ≫ jb) hv
    _ = u ≫ (r ≫ jb) := Category.assoc u r jb
    _ = u ≫ (l ≫ ja) := congrArg (fun k => u ≫ k) hw.symm
    _ = _ := (Category.assoc u l ja).symm

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b a) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) =
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a :=
  nativeSameFOriginalLeftReducedClosedFibreTriple_postVertex f a b c _
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_snd f a b c)

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b c) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) =
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a :=
  nativeSameFOriginalLeftReducedClosedFibreTriple_postVertex f a b c _
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overVertex_fst f a b c)

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst
end HigherReconstruction.D5ActualAffine
end
