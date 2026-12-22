import HigherReconstruction.HRMarkedCFAffineDomain31
import Mathlib.Data.Real.Basic

/-! The original CF first-aerial slice, near the S1 cluster consisting of
the first two aerial labels. At scale ρ the two entries are i and i+ρu.
Forgetting the moving label leaves the same outer chart, including the
remaining aerial labels and all ordered real labels. This is the open
blow-down formula, not the construction of a compactification. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star

variable {b n : ℕ}

def cf31A5S1PairMoving (b : ℕ) : Fin (b+2) := (0 : Fin (b+1)).succ

def cf31A5S1PairMerge (b : ℕ) : Fin (b+2) → Fin (b+1) :=
  Fin.cases 0 (Fin.cases 0 (fun i : Fin b => i.succ))

def cf31A5S1PairMergeVertex (b n : ℕ) : Vertex (b+1) n → Vertex b n
  | .inl i => .inl (cf31A5S1PairMerge b i)
  | .inr j => .inr j

def cf31A5S1PairChart (x : Chart ℝ b n) (ρ : ℝ) (u : ℝ × ℝ) : Chart ℝ (b+1) n
  | .inl (j,f) => Fin.cases (if f then 1+ρ*u.2 else ρ*u.1)
      (fun i => x (.inl (i,f))) j
  | .inr j => x (.inr j)

def cf31A5S1PairVelocity (v : Chart ℝ b n) (ρ : ℝ) (w : ℝ × ℝ) : Chart ℝ (b+1) n
  | .inl (j,f) => Fin.cases (if f then ρ*w.2 else ρ*w.1)
      (fun i => v (.inl (i,f))) j
  | .inr j => v (.inr j)

/-- In the original chart, dropping the two coordinates of the moving
aerial label is the same outer-coordinate read at every scale. -/
def cf31A5S1PairForget (y : Chart ℝ (b+1) n) : Chart ℝ b n
  | .inl (j,f) => y (.inl (j.succ,f))
  | .inr j => y (.inr j)

theorem cf31A5S1PairForget_chart31 (x : Chart ℝ b n) (ρ : ℝ) (u : ℝ × ℝ) :
    cf31A5S1PairForget (cf31A5S1PairChart x ρ u) = x := by
  funext j
  rcases j with ⟨i,f⟩ | i
  · rfl
  · rfl

theorem cf31A5S1PairAerial_zero31 (x : Chart ℝ b n) (u : ℝ × ℝ)
    (i : Fin (b+2)) :
    aerial (cf31A5S1PairChart x 0 u) i = aerial x (cf31A5S1PairMerge b i) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change ((0 : ℝ)*u.1, 1+0*u.2) = (0,1)
      simp only [zero_mul, add_zero]
    | succ j => rfl

theorem cf31A5S1PairSpeed_zero31 (v : Chart ℝ b n) (w : ℝ × ℝ)
    (i : Fin (b+2)) :
    speed (cf31A5S1PairVelocity v 0 w) i = speed v (cf31A5S1PairMerge b i) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      change ((0 : ℝ)*w.1, 0*w.2) = (0,0)
      simp only [zero_mul]
    | succ j => rfl

theorem cf31A5S1PairPoint_zero31 (x : Chart ℝ b n) (u : ℝ × ℝ)
    (i : Vertex (b+1) n) :
    point (cf31A5S1PairChart x 0 u) i = point x (cf31A5S1PairMergeVertex b n i) := by
  cases i with
  | inl j => exact cf31A5S1PairAerial_zero31 x u j
  | inr j => rfl

theorem cf31A5S1PairTangent_zero31 (v : Chart ℝ b n) (w : ℝ × ℝ)
    (i : Vertex (b+1) n) :
    tangent (cf31A5S1PairVelocity v 0 w) i =
      tangent v (cf31A5S1PairMergeVertex b n i) := by
  cases i with
  | inl j => exact cf31A5S1PairSpeed_zero31 v w j
  | inr j => rfl

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairForget_chart31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairAerial_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairSpeed_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairPoint_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairTangent_zero31
