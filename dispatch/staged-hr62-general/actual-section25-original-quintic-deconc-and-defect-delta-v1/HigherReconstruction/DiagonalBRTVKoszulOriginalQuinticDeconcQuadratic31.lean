import HigherReconstruction.HHBarDGCore

/-! The six exact cuts of the five-letter word, and the actual quadratic
evaluations of a modification which starts at the current length.
The two cuts with an empty component contribute zero, not a unit term. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
universe u
variable {k A T : Type u} [Field k] [Ring T] [Algebra k T]

theorem originalQuintic_deconc_splits31 (a d e f y : A) :
    splits [a,d,e,f,y] =
      [([], [a,d,e,f,y]), ([a], [d,e,f,y]), ([a,d], [e,f,y]),
       ([a,d,e], [f,y]), ([a,d,e,f], [y]), ([a,d,e,f,y], [])] := rfl

theorem originalPlusTransfer_firstLength_quadraticSame31
    (g : A → ℤ) (F' F : Words k A →ₗ[k] T) (w : List A)
    (nil' : F' (word []) = 0) (nil : F (word []) = 0)
    (before : ∀ v : List A, v.length < w.length → F' (word v) = F (word v)) :
    DGSide.quadratic g F' (word w) = DGSide.quadratic g F (word w) := by
  rw [DGSide.quadratic_word,DGSide.quadratic_word]
  congr 1
  apply List.map_congr_left
  rintro ⟨l,r⟩ mem
  by_cases left : l = []
  · simp [left,nil',nil]
  by_cases right : r = []
  · simp [right,nil',nil]
  have len := congrArg List.length (mem_splits.mp mem)
  rw [List.length_append] at len
  have lpos := List.length_pos_iff.mpr left
  have rpos := List.length_pos_iff.mpr right
  rw [before l (by omega),before r (by omega)]

#print axioms originalQuintic_deconc_splits31
#print axioms originalPlusTransfer_firstLength_quadraticSame31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
