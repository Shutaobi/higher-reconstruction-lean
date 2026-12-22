import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairOpenCover

/-! The right arrow on the genuine left-reduced pair, obtained by the
ordinary Scheme.OpenCover gluing universal property. On every old basic
window it is precisely the same right radical quotient face. The
ordinary right comparison and uniqueness use the literal reduction
monomorphism of the right chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

private theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_local
    (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f t ≫
      (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b) =
    nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t ≫
      nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b := by
  rw [← Category.assoc]
  exact nativeSameFOriginalReducedClosedFibreBasicIndex_toLeftReducedPair_right_read f a b t

private theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_compatible
    (t s : nativeSameFFiniteOldPairBasicIndex X a b) :
    pullback.fst ((nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f t)
        ((nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f s) ≫
      nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t =
    pullback.snd ((nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f t)
        ((nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f s) ≫
      nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b s := by
  let C := nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b
  let m := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
    newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b
  let p := pullback.fst (C.f t) (C.f s)
  let q := pullback.snd (C.f t) (C.f s)
  let u := nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t
  let v := nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b s
  letI : Mono r := nativeSameFClosedFibreChartReductionSpec_mono f (nativeSameFFiniteAffineOpen X b)
  have ht : C.f t ≫ m = u ≫ r := nativeSameFOriginalLeftReducedClosedFibrePair_right_local f a b t
  have hs : C.f s ≫ m = v ≫ r := nativeSameFOriginalLeftReducedClosedFibrePair_right_local f a b s
  have h : p ≫ C.f t = q ≫ C.f s := pullback.condition
  change p ≫ u = q ≫ v
  apply (cancel_mono r).mp
  calc
    (p ≫ u) ≫ r = p ≫ (C.f t ≫ m) := by rw [Category.assoc, ← ht]
    _ = (p ≫ C.f t) ≫ m := (Category.assoc _ _ _).symm
    _ = (q ≫ C.f s) ≫ m := by rw [h]
    _ = (q ≫ v) ≫ r := by rw [Category.assoc, Category.assoc, hs]

def nativeSameFOriginalLeftReducedClosedFibrePair_right :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶
      nativeSameFOriginalReducedClosedFibrePairVertex f b :=
  (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).glueMorphisms
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_right_compatible f a b)

theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_reads
    (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f t ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b =
    nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t :=
  (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).ι_glueMorphisms
    (nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_right_compatible f a b) t

theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibrePair_right f a b ≫
        nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b =
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b := by
  apply (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).hom_ext
  intro t
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b
  let p := (nativeSameFOriginalLeftReducedClosedFibrePairOpenCover f a b).f t
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_right f a b
  calc
    p ≫ (q ≫ r) = (p ≫ q) ≫ r := (Category.assoc _ _ _).symm
    _ = nativeSameFOriginalReducedClosedFibreBasicIndex_toRightVertex f a b t ≫ r :=
      congrArg (fun g => g ≫ r) (nativeSameFOriginalLeftReducedClosedFibrePair_right_reads f a b t)
    _ = _ := (nativeSameFOriginalLeftReducedClosedFibrePair_right_local f a b t).symm

theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_unique
    (g : nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶ nativeSameFOriginalReducedClosedFibrePairVertex f b)
    (hg : g ≫ nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b =
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
        newPairRight (nativeSameFOriginalClosedFibreAtlasData f) a b) :
    g = nativeSameFOriginalLeftReducedClosedFibrePair_right f a b := by
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b
  letI : Mono r := nativeSameFClosedFibreChartReductionSpec_mono f (nativeSameFFiniteAffineOpen X b)
  exact (cancel_mono r).mp (hg.trans (nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary f a b).symm)

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_right_reads
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_right_unique
end HigherReconstruction.D5ActualAffine
end
