import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusTransferCurvedBianchi31

/-! The empty and singleton defects are exact low rows of the same
plus convention, independent of the later source square induction. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
open HigherReconstruction.HHBarMap
universe u
variable {k A : Type u} [Field k]
  (X : HigherReconstruction.HHPrimitive.COS.AlgebraDG k) (g : A → ℤ)
  (m : List A → Letters k A) (F : Words k A →ₗ[k] X.T)

theorem originalPlusTransfer_emptyDefect31 (h₀ : F (word []) = 0) :
    originalPlusTransferDefect31 X g m F (word []) = 0 := by
  have source : insertionBar g m (word ([] : List A)) = 0 := by
    rw [insertionBar_word, show insertionSites ([] : List A) = [] from rfl]
    simp only [List.map_nil,List.sum_nil]
  have target : DGSide.quadratic g F (word []) = 0 := by
    rw [DGSide.quadratic_word]
    simp [splits,h₀]
  simp only [originalPlusTransferDefect31,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.comp_apply,source,target,h₀,map_zero,sub_zero,add_zero]

theorem originalPlusTransfer_unaryDefect31
    (h₀ : F (word []) = 0) (a : A) (h₁ : m [a] = 0)
    (closed : X.d (F (word [a])) = 0) :
    originalPlusTransferDefect31 X g m F (word [a]) = 0 := by
  have source : insertionBar g m (word [a]) = 0 := by
    rw [insertionBar_word, show insertionSites [a] = [([],[a],[])] from rfl]
    simp [insertAt,h₁]
  have target : DGSide.quadratic g F (word [a]) = 0 := by
    rw [DGSide.quadratic_word]
    simp [splits,h₀]
  simp only [originalPlusTransferDefect31,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.comp_apply,source,target,closed,map_zero,sub_zero,add_zero]

#print axioms originalPlusTransfer_emptyDefect31
#print axioms originalPlusTransfer_unaryDefect31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
