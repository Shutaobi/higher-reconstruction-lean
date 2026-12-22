import HigherReconstruction.DiagonalBRTVCWBoundedSingularStage

/-! Scalars in the genuine Ω transition and in the single-cut cup
carry the same integer parity, including negative degrees. This
leaf covers only scalar factors; it does not assert the tensor,
index-transport, or Leibniz diagrams. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k]

theorem cupExteriorSign_add31 (r s : ℤ) :
    exteriorSign k (r+s) = exteriorSign k r * exteriorSign k s := by
  unfold exteriorSign
  by_cases hr : r % 2 = 0
  · by_cases hs : s % 2 = 0
    · have h : (r+s) % 2 = 0 := by omega
      simp [hr,hs,h]
    · have h : (r+s) % 2 ≠ 0 := by omega
      simp [hr,hs,h]
  · by_cases hs : s % 2 = 0
    · have h : (r+s) % 2 ≠ 0 := by omega
      simp [hr,hs,h]
    · have h : (r+s) % 2 = 0 := by omega
      simp [hr,hs,h]

theorem cupSign_transition_first31 (r s : ℤ) (m t : ℕ) :
    exteriorSign k ((m : ℤ)*r + ((t+1 : ℕ) : ℤ)*s) * exteriorSign k r =
      exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r + (t : ℤ)*s) := by
  have h : (m : ℤ)*r + ((t+1 : ℕ) : ℤ)*s = ((m : ℤ)*r + (t : ℤ)*s) + s := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [h,cupExteriorSign_add31 k ((m : ℤ)*r + (t : ℤ)*s) s,cupExteriorSign_add31 k r s]
  ring

theorem cupSign_transition_second31 (r s : ℤ) (m t : ℕ) :
    exteriorSign k (((m+1 : ℕ) : ℤ)*r + (t : ℤ)*s) * exteriorSign k s =
      exteriorSign k (r+s) * exteriorSign k ((m : ℤ)*r + (t : ℤ)*s) := by
  have h : ((m+1 : ℕ) : ℤ)*r + (t : ℤ)*s = ((m : ℤ)*r + (t : ℤ)*s) + r := by
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  rw [h,cupExteriorSign_add31 k ((m : ℤ)*r + (t : ℤ)*s) r,cupExteriorSign_add31 k r s]
  ring

theorem cupSign_assoc31 (r s z : ℤ) (m n t uₒ : ℕ) :
    exteriorSign k ((m : ℤ)*r + (t : ℤ)*s) *
      exteriorSign k ((n : ℤ)*(r+s) + ((t+uₒ : ℕ) : ℤ)*z) =
    exteriorSign k ((n : ℤ)*s + (uₒ : ℤ)*z) *
      exteriorSign k (((m+n : ℕ) : ℤ)*r + (t : ℤ)*(s+z)) := by
  rw [← cupExteriorSign_add31, ← cupExteriorSign_add31]
  apply congrArg (exteriorSign k)
  simp only [Nat.cast_add]
  ring

#print axioms cupExteriorSign_add31
#print axioms cupSign_transition_first31
#print axioms cupSign_transition_second31
#print axioms cupSign_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
