import HigherReconstruction.HHBarLiftTop
import HigherReconstruction.HHBarSmithProject

/-! Length, not suspended grade, controls the first unprocessed row of
the real insertion bar. A zero unary part is enough for the length
drop; neither it nor the first-letter projection presupposes a Model
whose source square already vanishes globally. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.KoszulChoice
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.HHBarMap
  HigherReconstruction.HHBarMap.DGSide.Lift
  HigherReconstruction.Characteristic.Unfold
universe u
variable {k A : Type u} [Field k] (g : A → ℤ) (m : List A → Letters k A)

theorem originalPlusInsertion_mem_short31 (hu : ∀ a, m [a] = 0) (w : List A) :
    insertionBar g m (word w) ∈ Short k A w.length := by
  rw [insertionBar_word]
  apply sum_members
  intro p hp
  obtain ⟨⟨l,t,r⟩,mem,rfl⟩ := List.mem_map.mp hp
  obtain ⟨e,ne⟩ := mem_insertionSites.mp mem
  subst w
  by_cases h : 2 ≤ t.length
  · apply Submodule.smul_mem
    apply short_mono _ (mul_short (l.length + 1) r.length
      (mul_short l.length 1 (word_short l (by omega)) (letter_short (m t)))
      (word_short r (by omega)))
    simp only [List.length_append]
    omega
  match t with
  | [] => contradiction
  | [a] => simp [insertAt,hu]
  | _::_::_ => simp at h

theorem originalPlusInsertion_firstLength_square_letter31 (hm : Parity g g 1 m)
    {w : List A} (ne : w ≠ [])
    (below : Fil w.length ((insertionBar g m).comp (insertionBar g m))) :
    let U := ((insertionBar g m).comp (insertionBar g m)) (word w)
    U = letter (corestrict U) :=
  relative_letter (Smith.square_relative hm) rfl rfl ne below

#print axioms originalPlusInsertion_mem_short31
#print axioms originalPlusInsertion_firstLength_square_letter31
end HigherReconstruction.ContactDescent.Small.KoszulChoice
end
