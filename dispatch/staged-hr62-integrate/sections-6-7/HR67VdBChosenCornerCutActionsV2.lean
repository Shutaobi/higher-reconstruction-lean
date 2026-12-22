import HigherReconstruction.HR67VdBChosenCornerDecomposition

/-! Compatibility of the same literal corner cut with each of its two
middle-mark actions. This uses only the projection in the given X. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.OriginalTensorWords

open scoped Classical

universe u
variable {k I X : Type u} [Field k] [AddCommGroup X] [Module k X]
  (L R : (I → k) →ₐ[k] Module.End k X)
  (comm : ∀ s t : I → k, Commute (L s) (R t))

include comm

theorem vdBChosenCornerCut_actions_exact (i j : I) (s t : I → k) (x : X) :
    vdBChosenCornerCut L R i j (L s (R t x)) =
      (s i * t j) • vdBChosenCornerCut L R i j x := by
  apply Subtype.ext
  exact congrArg (fun f : Module.End k X => f x) (vdBCornerProjection_actions L R comm i j s t)

theorem vdBChosenCornerCut_rightMark (i j : I) (x : X) :
    vdBChosenCornerCut L R i j (R (vdBSplitVertex k j) x) =
      vdBChosenCornerCut L R i j x := by
  have h := vdBChosenCornerCut_actions_exact L R comm i j (1 : I → k) (vdBSplitVertex k j) x
  rw [map_one] at h
  change vdBChosenCornerCut L R i j (R (vdBSplitVertex k j) x) =
    ((1 : I → k) i * vdBSplitVertex k j j) • vdBChosenCornerCut L R i j x at h
  simpa [vdBSplitVertex] using h

theorem vdBChosenCornerCut_leftMark (i j : I) (x : X) :
    vdBChosenCornerCut L R i j (L (vdBSplitVertex k i) x) =
      vdBChosenCornerCut L R i j x := by
  have h := vdBChosenCornerCut_actions_exact L R comm i j (vdBSplitVertex k i) (1 : I → k) x
  rw [map_one] at h
  change vdBChosenCornerCut L R i j (L (vdBSplitVertex k i) x) =
    (vdBSplitVertex k i i * (1 : I → k) j) • vdBChosenCornerCut L R i j x at h
  simpa [vdBSplitVertex] using h

#print axioms vdBChosenCornerCut_actions_exact
#print axioms vdBChosenCornerCut_rightMark
#print axioms vdBChosenCornerCut_leftMark
end HigherReconstruction.PCDual.GZ.OriginalTensorWords
end
