import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Cutoff comparison between ordinary-arrow and all-arrow paths on a
fixed nonpositive degree. The counting statements apply to composable
paths by forgetting incidence, without a finiteness assumption on words. -/
namespace HigherReconstruction.PCDual.GZ.PathCofinal

variable {J : Type*} (w : J → ℕ)

def ordinaryCount (s : List J) : ℕ := (s.filter (fun a => w a = 0)).length

def negativeDegree (s : List J) : ℕ := (s.map w).sum

theorem ordinary_le_length (s : List J) : ordinaryCount w s ≤ s.length := by
  exact List.length_filter_le _ _

theorem length_le_ordinary_plus_degree (s : List J) :
    s.length ≤ ordinaryCount w s + negativeDegree w s := by
  induction s with
  | nil => simp [ordinaryCount,negativeDegree]
  | cons a s ih =>
    by_cases h : w a = 0
    · simp [ordinaryCount,negativeDegree,h] at ih ⊢
      omega
    · simp [ordinaryCount,negativeDegree,h] at ih ⊢
      omega

theorem cutoff_inclusion (s : List J) (r n : ℕ) (degree : negativeDegree w s = n) :
    (r + n ≤ s.length → r ≤ ordinaryCount w s) ∧
      (r ≤ ordinaryCount w s → r ≤ s.length) := by
  constructor
  · have h := length_le_ordinary_plus_degree w s
    omega
  · exact fun h => h.trans (ordinary_le_length w s)

#print axioms length_le_ordinary_plus_degree
#print axioms cutoff_inclusion
end HigherReconstruction.PCDual.GZ.PathCofinal
