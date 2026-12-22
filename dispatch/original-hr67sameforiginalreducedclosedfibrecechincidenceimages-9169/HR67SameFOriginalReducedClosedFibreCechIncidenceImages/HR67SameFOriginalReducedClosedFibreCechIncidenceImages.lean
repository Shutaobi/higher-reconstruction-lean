import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedTripleCartesian
import HROriginalKMNativePullbackRange

/-! The actual pair and triple domains used for the closed-fibre
Čech row have the images of the corresponding original intersections.
No extra cover or top-level sheaf cohomology is constructed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.HROriginalKMNativePullbackRange
universe u

private theorem nativeSameFReducedPullback_faceImage
    {Z A B G : Scheme.{u}} {i : Z ⟶ A} {j : Z ⟶ B}
    {p : A ⟶ G} {q : B ⟶ G} [IsOpenImmersion q] (P : IsPullback i j p q) :
    Set.range (i ≫ p).base = Set.range p.base ∩ Set.range q.base := by
  have hr : Set.range i.base = p.base ⁻¹' Set.range q.base := nativePullback_range P
  ext x
  constructor
  · rintro ⟨z, h⟩
    have h' : p.base (i.base z) = x := by simpa only [Scheme.comp_base_apply] using h
    have hx : i.base z ∈ p.base ⁻¹' Set.range q.base := by
      rw [← hr]
      exact ⟨z, rfl⟩
    change p.base (i.base z) ∈ Set.range q.base at hx
    exact ⟨⟨i.base z, h'⟩, h' ▸ hx⟩
  · rintro ⟨⟨y, h⟩, hq⟩
    have hy : y ∈ p.base ⁻¹' Set.range q.base := by
      change p.base y ∈ Set.range q.base
      exact h.symm ▸ hq
    rw [← hr] at hy
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, by simpa only [Scheme.comp_base_apply, hz] using h⟩

variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalReducedClosedFibreCech_pairImage :
    Set.range (nativeSameFOriginalLeftReducedClosedFibrePair_left f a b ≫
      nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base =
      Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base ∩
        Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f b).base := by
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f b
  exact nativeSameFReducedPullback_faceImage
    (nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback f a b)

theorem nativeSameFOriginalReducedClosedFibreCech_tripleImage :
    Set.range ((nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
        nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base =
      (Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f a).base ∩
        Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f b).base) ∩
          Set.range (nativeSameFOriginalReducedClosedFibreGluedChartIncl f c).base := by
  letI : IsOpenImmersion (nativeSameFOriginalReducedClosedFibreGluedChartIncl f c) :=
    nativeSameFOriginalReducedClosedFibreGluedChartIncl_open f c
  rw [Category.assoc, nativeSameFReducedPullback_faceImage
    ((nativeSameFOriginalReducedClosedFibreGlued_triple_isPullback f a b c).flip),
    nativeSameFOriginalReducedClosedFibreCech_pairImage f a b]

#print axioms nativeSameFOriginalReducedClosedFibreCech_pairImage
#print axioms nativeSameFOriginalReducedClosedFibreCech_tripleImage
end HigherReconstruction.D5ActualAffine
end
