import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic.Ring

/-! The original A.5 lower cluster containing exactly two consecutive
ground labels and no aerial labels, in the same first-aerial chart.
The pivot l retains its outer location q_l. The new slot l+1 has
location q_l+ρ. This is the two-point positive affine chart (0,1);
no unspecified relabelling or compactification is introduced. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31A5GroundPairExpand (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) : Chart ℝ b (n+1)
  | .inl k => x (.inl k)
  | .inr i => if i = l.succ then x (.inr l) + ρ else x (.inr (l.predAbove i))

def cf31A5GroundPairReduce (l : Fin n) (y : Chart ℝ b (n+1)) : Chart ℝ b n
  | .inl k => y (.inl k)
  | .inr i => y (.inr (l.succ.succAbove i))

def cf31A5GroundPairScale (l : Fin n) (y : Chart ℝ b (n+1)) : ℝ :=
  y (.inr l.succ) - y (.inr l.castSucc)

def cf31A5GroundPairInward (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ i : Fin n, l < i → x (.inr l) + ρ < x (.inr i)

private theorem cf31A5Pred_succAbove (l i : Fin n) :
    l.predAbove (l.succ.succAbove i) = i := by
  by_cases hi : i ≤ l
  · rw [Fin.succAbove_succ_of_le _ _ hi, Fin.predAbove_castSucc_of_le _ _ hi]
  · have hi' : l < i := lt_of_not_ge hi
    rw [Fin.succAbove_succ_of_lt _ _ hi', Fin.predAbove_succ_of_le _ _ hi'.le]

theorem cf31A5GroundPairExpand_retained31
    (l i : Fin n) (x : Chart ℝ b n) (ρ : ℝ) :
    cf31A5GroundPairExpand l x ρ (.inr (l.succ.succAbove i)) = x (.inr i) := by
  change (if l.succ.succAbove i = l.succ then x (.inr l) + ρ
    else x (.inr (l.predAbove (l.succ.succAbove i)))) = _
  rw [if_neg (Fin.succAbove_ne _ _), cf31A5Pred_succAbove]

theorem cf31A5GroundPairExpand_read31 (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) :
    cf31A5GroundPairExpand l x ρ (.inr l.castSucc) = x (.inr l) ∧
    cf31A5GroundPairExpand l x ρ (.inr l.succ) = x (.inr l) + ρ := by
  refine ⟨?_, ?_⟩
  · rw [← Fin.succAbove_succ_self l]
    exact cf31A5GroundPairExpand_retained31 l l x ρ
  · simp [cf31A5GroundPairExpand]

theorem cf31A5GroundPairExpand_aerial31 (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) (i : Fin (b+1)) :
    aerial (cf31A5GroundPairExpand l x ρ) i = aerial x i := by
  cases i using Fin.cases <;> rfl

theorem cf31A5GroundPairExpand_readInverse31 (l : Fin n) (x : Chart ℝ b n) (ρ : ℝ) :
    cf31A5GroundPairReduce l (cf31A5GroundPairExpand l x ρ) = x ∧
      cf31A5GroundPairScale l (cf31A5GroundPairExpand l x ρ) = ρ := by
  refine ⟨?_, ?_⟩
  · funext k
    rcases k with k | i
    · rfl
    · exact cf31A5GroundPairExpand_retained31 l i x ρ
  · obtain ⟨h₀,h₁⟩ := cf31A5GroundPairExpand_read31 l x ρ
    rw [cf31A5GroundPairScale, h₀, h₁]
    ring

theorem cf31A5GroundPairExpand_recover31 (l : Fin n) (y : Chart ℝ b (n+1)) :
    cf31A5GroundPairExpand l (cf31A5GroundPairReduce l y) (cf31A5GroundPairScale l y) = y := by
  funext k
  rcases k with k | i
  · rfl
  · by_cases hi : i = l.succ
    · subst i
      rw [(cf31A5GroundPairExpand_read31 l (cf31A5GroundPairReduce l y)
        (cf31A5GroundPairScale l y)).2]
      change y (.inr (l.succ.succAbove l)) +
        (y (.inr l.succ) - y (.inr l.castSucc)) = y (.inr l.succ)
      rw [Fin.succAbove_succ_self]
      ring
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi
      rw [← hj]
      exact cf31A5GroundPairExpand_retained31 l j (cf31A5GroundPairReduce l y)
        (cf31A5GroundPairScale l y)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairExpand_retained31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairExpand_readInverse31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5GroundPairExpand_recover31
