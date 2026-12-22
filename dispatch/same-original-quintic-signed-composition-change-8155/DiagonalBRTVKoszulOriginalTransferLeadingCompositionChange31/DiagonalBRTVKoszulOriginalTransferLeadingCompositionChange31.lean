import HigherReconstruction.DiagonalBRTVKoszulOriginalInsertionLeadingChange31
import HigherReconstruction.DiagonalBRTVKoszulOriginalPlusInsertionFirstLength31

/-! The new F is not evaluated on the first changed row of B-prime.
B-prime strictly lowers length, so the change in the composition is
the old F applied to the single newly inserted letter. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap
universe u
variable {k A V : Type u} [Field k] [AddCommGroup V] [Module k V] (g : A → ℤ)

theorem originalPlusTransfer_firstLength_compositionChange31
    (m' m : List A → Letters k A) (F' F : Words k A →ₗ[k] V)
    {w : List A} (ne : w ≠ [])
    (before : ∀ v : List A, v.length < w.length → m' v = m v)
    (unary' : ∀ a, m' [a] = 0) (fBefore : Fil w.length (F'-F)) :
    F' (insertionBar g m' (word w)) - F (insertionBar g m (word w)) =
      F (BarTriangular.letter (m' w - m w)) := by
  have lower := fBefore.kill (originalPlusInsertion_mem_short31 g m' unary' w)
  change F' (insertionBar g m' (word w)) - F (insertionBar g m' (word w)) = 0 at lower
  rw [sub_eq_zero.mp lower,← map_sub,originalPlusInsertion_firstLengthChange31 g m' m ne before]

#print axioms originalPlusTransfer_firstLength_compositionChange31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
