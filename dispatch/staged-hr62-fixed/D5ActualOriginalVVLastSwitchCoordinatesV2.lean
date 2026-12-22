import D5ActualOriginalVVReciprocalSlot
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! In an ordered real V/V overlap r<s, the actual switched slot
j=s−1 is h=q_r times its literal middle root product on the
left, and p_s on the right. This gives the true reciprocal
coordinate and second variable, not a guessed transition. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalVVLastSwitchSlot (s : Fin 5) : Fin 4 :=
  ⟨s.val - 1, by have h := s.isLt; omega⟩

private theorem originalVVLastSwitch_between (r s : Fin 5) (h : r < s) :
    r ≤ (originalVVLastSwitchSlot s).castSucc ∧ (originalVVLastSwitchSlot s).castSucc < s := by
  change r.val < s.val at h
  change r.val ≤ s.val - 1 ∧ s.val - 1 < s.val
  omega

omit [CharZero K] in
private theorem originalVVLastSwitch_no_middle (s : Fin 5) :
    strictBetween K (originalVVLastSwitchSlot s).castSucc s = 1 := by
  let f : Fin 5 → Cartan K :=
    fun k => if (originalVVLastSwitchSlot s).castSucc < k ∧ k < s then ell K k else 1
  have hx (k : Fin 5) : f k = 1 := by
    apply if_neg
    change ¬ (s.val - 1 < k.val ∧ k.val < s.val)
    omega
  change f 0 * f 1 * f 2 * f 3 * f 4 = 1
  simp only [hx, one_mul]

def originalVVLastSwitchLeftValue (r s : Fin 5) : EAt K r :=
  qAt K r * eAtCoeff K r (rightInterval K r (originalVVLastSwitchSlot s).castSucc)

omit [CharZero K] in
theorem originalVVLastSwitchLeft_read (r s : Fin 5) (h : r < s) :
    projectiveValueAt K r (originalVVLastSwitchSlot s) = originalVVLastSwitchLeftValue K r s := by
  unfold originalVVLastSwitchLeftValue
  rw [projectiveValueAt, if_neg (not_lt_of_ge (originalVVLastSwitch_between r s h).1)]

omit [CharZero K] in
theorem originalVVLastSwitchRight_read (r s : Fin 5) (h : r < s) :
    projectiveValueAt K s (originalVVLastSwitchSlot s) = pAt K s := by
  rw [projectiveValueAt, if_pos (originalVVLastSwitch_between r s h).2,
    originalVVLastSwitch_no_middle K s, map_one, mul_one]

def originalVVLastSwitchTransportedH (r s : Fin 5) (h : r < s) : SwitchedPivot K s (changingSlots r s) :=
  originalSwitchedPivotTransition K r s (le_of_lt h)
    (openSwitchedPivot K r (changingSlots r s) (originalVVLastSwitchLeftValue K r s))

theorem originalVVLastSwitch_p_inverse (r s : Fin 5) (h : r < s) :
    openSwitchedPivot K s (changingSlots r s) (pAt K s) * originalVVLastSwitchTransportedH K r s h = 1 := by
  have hm : originalVVLastSwitchSlot s ∈ changingSlots r s :=
    (mem_changingSlots r s _).mpr (originalVVLastSwitch_between r s h)
  have e := originalSwitchedPivotTransition_reciprocal_slot K r s (le_of_lt h)
    (originalVVLastSwitchSlot s) hm
  rw [originalVVLastSwitchLeft_read K r s h, originalVVLastSwitchRight_read K r s h] at e
  exact (mul_comm _ _).trans e

theorem originalVVLastSwitch_q_read (r s : Fin 5) (h : r < s) :
    openSwitchedPivot K s (changingSlots r s) (qAt K s) =
      originalVVLastSwitchTransportedH K r s h *
        openSwitchedPivot K s (changingSlots r s) (eAtCoeff K s (ell K s)) := by
  let f := openSwitchedPivot K s (changingSlots r s)
  let k := originalVVLastSwitchTransportedH K r s h
  have e : f (pAt K s) * k = 1 := originalVVLastSwitch_p_inverse K r s h
  have c : f (pAt K s) * f (qAt K s) = f (eAtCoeff K s (ell K s)) :=
    ((f.map_mul _ _).symm.trans (congrArg f (universal_residual_pq K s)))
  change f (qAt K s) = k * f (eAtCoeff K s (ell K s))
  calc
    _ = (f (pAt K s) * k) * f (qAt K s) := by rw [e, one_mul]
    _ = k * (f (pAt K s) * f (qAt K s)) := by ring
    _ = _ := congrArg (fun y => k * y) c

#print axioms originalVVLastSwitchLeft_read
#print axioms originalVVLastSwitchRight_read
#print axioms originalVVLastSwitch_p_inverse
#print axioms originalVVLastSwitch_q_read
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient
end
