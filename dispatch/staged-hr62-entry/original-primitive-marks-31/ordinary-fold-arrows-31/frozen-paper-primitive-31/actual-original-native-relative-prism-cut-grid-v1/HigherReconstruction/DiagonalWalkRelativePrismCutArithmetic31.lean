import HigherReconstruction.DiagonalWalkRecursion

/-! Cut indices for the literal walk prism. A collapse removes
only its interior cut, if that cut belongs to the selected
initial segment of left vertices. This file changes no words
or coefficients. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk

def collapseLeftCount31 (l q : ℕ) : ℕ := if q<l then l-1 else l

def collapseCutUp31 (q j : ℕ) : ℕ := if j≤q then j else j+1

def collapseCutDown31 (q i : ℕ) : ℕ := if i≤q then i else i-1

theorem collapseCutUp_bounds31 {l q j : ℕ} (hj : j≤collapseLeftCount31 l q) :
    collapseCutUp31 q j≤l ∧ collapseCutUp31 q j≠q+1 := by
  unfold collapseLeftCount31 at hj
  unfold collapseCutUp31
  split at hj <;> split <;> constructor <;> omega

theorem collapseCutDown_bound31 {l q i : ℕ} (hi : i≤l) (hcut : i≠q+1) :
    collapseCutDown31 q i≤collapseLeftCount31 l q := by
  unfold collapseCutDown31 collapseLeftCount31
  split <;> split <;> omega

theorem collapseCutDownUp31 (q j : ℕ) : collapseCutDown31 q (collapseCutUp31 q j)=j := by
  by_cases h : j≤q
  · simp only [collapseCutUp31, if_pos h, collapseCutDown31]
  · have h' : ¬ (j+1≤q) := by omega
    calc
      collapseCutDown31 q (collapseCutUp31 q j)=j+1-1 := by
        rw [collapseCutUp31,if_neg h,collapseCutDown31,if_neg h']
      _ = j := by omega

theorem collapseCutUpDown31 (q i : ℕ) (hcut : i≠q+1) :
    collapseCutUp31 q (collapseCutDown31 q i)=i := by
  by_cases h : i≤q
  · simp only [collapseCutDown31, if_pos h, collapseCutUp31]
  · have h' : ¬ (i-1≤q) := by omega
    calc
      collapseCutUp31 q (collapseCutDown31 q i)=i-1+1 := by
        rw [collapseCutDown31,if_neg h,collapseCutUp31,if_neg h']
      _ = i := by omega

#print axioms collapseCutUp_bounds31
#print axioms collapseCutDown_bound31
#print axioms collapseCutDownUp31
#print axioms collapseCutUpDown31
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
