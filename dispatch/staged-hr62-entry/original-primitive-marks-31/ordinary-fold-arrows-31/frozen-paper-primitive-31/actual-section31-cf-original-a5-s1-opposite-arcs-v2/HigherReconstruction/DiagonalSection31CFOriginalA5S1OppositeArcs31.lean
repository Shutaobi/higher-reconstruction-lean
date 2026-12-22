import HigherReconstruction.DiagonalSection31CFOriginalA5S1AerialPairRows31
import HigherReconstruction.DiagonalAngularFaceCensus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! One original codimension-one graph, not an A.8 top-dimensional
replacement. For the CF A.5(b) cluster of the first two aerial labels,
use the regularized internal rows proved on the positive scale; for
external edges retain the actual row of the contracted endpoints.
Two distinct original slots carrying opposite internal arcs give two
equal rows at the face. This is a local coefficient, not a measurement
or construction of the published face. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical
open Motion.Stokes.Configuration (Arc)

variable {b n : ℕ}

def cf31A5S1PairForward (b n : ℕ) : Arc (b+1) n :=
  (0, .inl (cf31A5S1PairMoving b))

def cf31A5S1PairReverse (b n : ℕ) : Arc (b+1) n :=
  (cf31A5S1PairMoving b, .inl 0)

def cf31A5S1PairRegRow (x v : Chart ℝ b n) (ρ : ℝ) (u w : ℝ × ℝ)
    (e : Arc (b+1) n) : ℝ :=
  if e = cf31A5S1PairForward b n then TwoAerial.internal ρ u.1 u.2 w.1 w.2
  else if e = cf31A5S1PairReverse b n then TwoAerial.All.reverse ρ u.1 u.2 w.1 w.2
  else printedCFAngleForm31 (cf31A5S1PairChart x ρ u) (cf31A5S1PairVelocity v ρ w) e.1 e.2

theorem cf31A5S1PairRegularizedRow_away31 (x v : Chart ℝ b n) (u w : ℝ × ℝ)
    {ρ : ℝ} (hρ : ρ ≠ 0) (e : Arc (b+1) n) :
    cf31A5S1PairRegRow x v ρ u w e =
      printedCFAngleForm31 (cf31A5S1PairChart x ρ u) (cf31A5S1PairVelocity v ρ w)
        e.1 e.2 := by
  by_cases h₁ : e = cf31A5S1PairForward b n
  · subst e
    rw [cf31A5S1PairRegRow, if_pos rfl]
    exact (cf31A5S1PairInternalRows_away31 x v u w hρ).1.symm
  · by_cases h₂ : e = cf31A5S1PairReverse b n
    · subst e
      rw [cf31A5S1PairRegRow, if_neg h₁, if_pos rfl]
      exact (cf31A5S1PairInternalRows_away31 x v u w hρ).2.symm
    · rw [cf31A5S1PairRegRow, if_neg h₁, if_neg h₂]

theorem cf31A5S1PairRegularizedExternal_zero31 (x v : Chart ℝ b n)
    (u w : ℝ × ℝ) (e : Arc (b+1) n)
    (h₁ : e ≠ cf31A5S1PairForward b n) (h₂ : e ≠ cf31A5S1PairReverse b n) :
    cf31A5S1PairRegRow x v 0 u w e =
      printedCFAngleForm31 x v (cf31A5S1PairMerge b e.1)
        (cf31A5S1PairMergeVertex b n e.2) := by
  rw [cf31A5S1PairRegRow, if_neg h₁, if_neg h₂]
  exact cf31A5S1PairExternalRow_zero31 x v u w e.1 e.2

theorem cf31A5S1PairRegularizedInternal_zero31 (x v : Chart ℝ b n) (u w : ℝ × ℝ) :
    cf31A5S1PairRegRow x v 0 u w (cf31A5S1PairForward b n) = dArg u w ∧
    cf31A5S1PairRegRow x v 0 u w (cf31A5S1PairReverse b n) = dArg u w := by
  have hn : cf31A5S1PairReverse b n ≠ cf31A5S1PairForward b n := by
    intro h
    have hf := congrArg (fun e : Arc (b+1) n => e.1.val) h
    change 1 = 0 at hf
    omega
  refine ⟨?_, ?_⟩
  · rw [cf31A5S1PairRegRow, if_pos rfl]
    exact TwoAerial.internal_zero u.1 u.2 w.1 w.2
  · rw [cf31A5S1PairRegRow, if_neg hn, if_pos rfl]
    exact TwoAerial.All.reversed_at u.1 u.2 w.1 w.2

/-- The actual oriented edge set with a chosen order used for both
the rows and the tangent frame. CF normalization is once per row. -/
theorem cf31A5S1PairOppositeArcs_boundaryCoeff_zero31
    (C : FaceCensus.Codim (b+1) n) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (labels : ι ≃ ↥C.arcs) (x : Chart ℝ b n) (u : ℝ × ℝ)
    (v : ι → Chart ℝ b n) (w : ι → ℝ × ℝ)
    {i j : ι} (hne : i ≠ j)
    (hi : (labels i).val = cf31A5S1PairForward b n)
    (hj : (labels j).val = cf31A5S1PairReverse b n) :
    (Matrix.of (fun q k =>
      cf31A5S1PairRegRow x (v k) 0 u (w k) (labels q).val / (2 * Real.pi)) :
      Matrix ι ι ℝ).det = 0 := by
  apply Matrix.det_zero_of_row_eq hne
  funext k
  change cf31A5S1PairRegRow x (v k) 0 u (w k) (labels i).val / (2 * Real.pi) =
    cf31A5S1PairRegRow x (v k) 0 u (w k) (labels j).val / (2 * Real.pi)
  rw [hi, hj, (cf31A5S1PairRegularizedInternal_zero31 x (v k) u (w k)).1,
    (cf31A5S1PairRegularizedInternal_zero31 x (v k) u (w k)).2]

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairRegularizedRow_away31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairRegularizedExternal_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairRegularizedInternal_zero31
#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31A5S1PairOppositeArcs_boundaryCoeff_zero31
