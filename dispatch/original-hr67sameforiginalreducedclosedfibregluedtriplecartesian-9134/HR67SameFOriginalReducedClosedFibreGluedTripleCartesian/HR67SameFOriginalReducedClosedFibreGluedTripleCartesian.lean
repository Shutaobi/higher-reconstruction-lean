import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData

/-! The existing original reduced triple is the intersection of the
literal two-face overlap with the third chart in the *same* glued
reduced fibre. The comparison is a pasted cartesian square on the
chosen triple and preserves both original projections. In particular
the input two-face cone has a unique lift without selecting a new
triple representative or a new cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalReducedClosedFibreGlued_triple_isPullback :
    IsPullback
      (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_right f a c)
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c)
      (nativeSameFOriginalReducedClosedFibreGluedChartIncl f c)
      (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f a) := by
  let l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left f a c
  letI : IsOpenImmersion l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a b
  letI : IsOpenImmersion l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a c
  have left : IsPullback (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c)
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c) l₂ l₁ :=
    (IsPullback.of_hasPullback l₁ l₂).flip
  exact left.paste_horiz ((nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback f a c).flip)

theorem nativeSameFOriginalReducedClosedFibreGlued_triple_lift_unique
    {Z : Scheme.{u}}
    (u : Z ⟶ nativeSameFOriginalLeftReducedClosedFibrePair f a b)
    (v : Z ⟶ nativeSameFOriginalReducedClosedFibrePairVertex f c)
    (h : v ≫ nativeSameFOriginalReducedClosedFibreGluedChartIncl f c =
      u ≫ (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f a)) :
    ∃! w : Z ⟶ nativeSameFOriginalLeftReducedClosedFibreTriple f a b c,
      w ≫ (nativeSameFOriginalLeftReducedClosedFibreTriple_snd f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_right f a c) = v ∧
        w ≫ nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c = u := by
  let P := nativeSameFOriginalReducedClosedFibreGlued_triple_isPullback f a b c
  refine ⟨P.lift v u h, ⟨P.lift_fst v u h, P.lift_snd v u h⟩, ?_⟩
  intro w hw
  exact P.hom_ext (hw.1.trans (P.lift_fst v u h).symm)
    (hw.2.trans (P.lift_snd v u h).symm)

#print axioms nativeSameFOriginalReducedClosedFibreGlued_triple_isPullback
#print axioms nativeSameFOriginalReducedClosedFibreGlued_triple_lift_unique
end HigherReconstruction.D5ActualAffine
end
