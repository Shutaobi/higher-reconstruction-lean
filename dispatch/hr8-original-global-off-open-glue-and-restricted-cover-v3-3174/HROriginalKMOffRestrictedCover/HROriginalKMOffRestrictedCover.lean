import HROriginalKMOffOpenIdentityGlue

/-! Restrict a family of actual open immersions to a map whose
image it covers. The chart objects are genuine Scheme pullbacks,
with the original order of the two projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictedCover
universe u v
variable {T B : Scheme.{u}} {I : Type v} (q : T ⟶ B)
variable (U : I → Scheme.{u}) (j : ∀ i, U i ⟶ B) (hj : ∀ i, IsOpenImmersion (j i))
variable (hc : ∀ x : T, ∃ i, q.base x ∈ Set.range (j i).base)

def relativeCutOpenCover : Scheme.OpenCover.{v} T := by
  refine Scheme.Cover.mkOfCovers I (fun i => pullback q (j i)) (fun i => pullback.fst q (j i)) ?_ ?_
  · intro x
    obtain ⟨i, hi⟩ := hc x
    letI := hj i
    have hr : x ∈ Set.range (pullback.fst q (j i)).base := by
      rw [IsOpenImmersion.range_pullback_fst_of_right]
      exact hi
    obtain ⟨y, hy⟩ := hr
    exact ⟨i, y, hy⟩
  · intro i
    letI := hj i
    infer_instance

theorem relativeCutOpenCover_commutes (i : I) :
    (relativeCutOpenCover q U j hj hc).f i ≫ q = pullback.snd q (j i) ≫ j i :=
  pullback.condition

#print axioms relativeCutOpenCover
#print axioms relativeCutOpenCover_commutes
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOffRestrictedCover
