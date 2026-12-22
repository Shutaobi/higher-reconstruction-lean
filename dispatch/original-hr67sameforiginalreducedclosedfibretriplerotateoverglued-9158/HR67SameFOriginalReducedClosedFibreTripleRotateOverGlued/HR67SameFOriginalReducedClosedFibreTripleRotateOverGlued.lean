import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData

/-! The actual cyclic correction in the reduced glue data also lies
over the identity of the same glued reduced fibre. Its second read
uses the literal (a,b)-swap of the correction; its first read follows
from the two projections of the existing target triple. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b c : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b a) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) =
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let v := nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a
  let u := nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c
  let s := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b
  let l' := nativeSameFOriginalLeftReducedClosedFibrePair_left f b a
  let r := nativeSameFOriginalLeftReducedClosedFibrePair_right f a b
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let j₀ := nativeSameFOriginalReducedClosedFibreGluedChartIncl f a
  let j₁ := nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  have ht : t ≫ v = u ≫ s := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_fac f a b c
  have hs : s ≫ l' = r := nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a b
  have hpair : l ≫ j₀ = r ≫ j₁ :=
    (nativeSameFOriginalReducedClosedFibreGlued_pair_isPullback f a b).w
  change t ≫ ((v ≫ l') ≫ j₁) = (u ≫ l) ≫ j₀
  calc
    _ = ((t ≫ v) ≫ l') ≫ j₁ := by simp only [Category.assoc]
    _ = ((u ≫ s) ≫ l') ≫ j₁ :=
      congrArg (fun k : nativeSameFOriginalLeftReducedClosedFibreTriple f a b c ⟶
        nativeSameFOriginalLeftReducedClosedFibrePair f b a => (k ≫ l') ≫ j₁) ht
    _ = (u ≫ r) ≫ j₁ :=
      congrArg (fun k => k ≫ j₁) ((Category.assoc u s l').trans (congrArg (fun k => u ≫ k) hs))
    _ = u ≫ (r ≫ j₁) := Category.assoc u r j₁
    _ = u ≫ (l ≫ j₀) := congrArg (fun k => u ≫ k) hpair.symm
    _ = _ := (Category.assoc u l j₀).symm

theorem nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst :
    nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c ≫
      ((nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b c) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f b) =
      (nativeSameFOriginalLeftReducedClosedFibreTriple_fst f a b c ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f a b) ≫
          nativeSameFOriginalReducedClosedFibreGluedChartIncl f a := by
  let t := nativeSameFOriginalLeftReducedClosedFibreTriple_rotate f a b c
  let j := nativeSameFOriginalReducedClosedFibreGluedChartIncl f b
  let l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left f b c
  let l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left f b a
  letI : IsOpenImmersion l₁ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f b c
  letI : IsOpenImmersion l₂ := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f b a
  have h : nativeSameFOriginalLeftReducedClosedFibreTriple_fst f b c a ≫ l₁ =
      nativeSameFOriginalLeftReducedClosedFibreTriple_snd f b c a ≫ l₂ :=
    pullback.condition
  exact (congrArg (fun k => t ≫ (k ≫ j)) h).trans
    (nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd f a b c)

#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_snd
#print axioms nativeSameFOriginalLeftReducedClosedFibreTriple_rotate_overGlued_fst
end HigherReconstruction.D5ActualAffine
end
