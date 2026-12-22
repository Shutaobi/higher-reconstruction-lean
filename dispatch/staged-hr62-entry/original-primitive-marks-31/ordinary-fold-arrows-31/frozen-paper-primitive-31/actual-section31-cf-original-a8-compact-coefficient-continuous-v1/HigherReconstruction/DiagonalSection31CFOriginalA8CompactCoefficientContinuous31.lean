import HigherReconstruction.DiagonalSection31CFOriginalA8CompactCoefficientRead31
import Mathlib.Topology.Instances.Matrix

/-! The actual ordered compact coefficient is continuous on the closed
chart patch whenever its phases and actual restricted derivative
columns are continuous there. No smoothness away from the sector is
needed to obtain this compact-patch property. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open scoped Classical

variable {b n : ℕ}

theorem cf31OriginalA8CompactPhaseCoefficient_continuousOn31
    (Θ : Slot b n → Chart ℝ b n → ℝ × ℝ)
    (L : Slot b n → Chart ℝ b n → Chart ℝ b n →L[ℝ] ℝ × ℝ)
    (K : Set (Chart ℝ b n))
    (hΘ : ∀ e, ContinuousOn (Θ e) K)
    (hL : ∀ e k, ContinuousOn (fun y => L e y (Pi.single k 1)) K) :
    ContinuousOn (cf31OriginalA8CompactPhaseCoefficient31 Θ L) K := by
  apply continuousOn_iff_continuous_restrict.mpr
  let A : K → Matrix (Slot b n) (Slot b n) ℝ := fun y =>
    Matrix.of (fun e k => cf31CircleForm (Θ e y.val) (L e y.val (Pi.single k 1)) /
      (2 * Real.pi))
  have hA : Continuous A := by
    apply continuous_matrix
    intro e k
    have hv : Continuous (fun y : K => Θ e y.val) := (hΘ e).restrict
    have hw : Continuous (fun y : K => L e y.val (Pi.single k 1)) := (hL e k).restrict
    change Continuous (fun y : K => cf31CircleForm (Θ e y.val) (L e y.val (Pi.single k 1)) /
      (2 * Real.pi))
    unfold cf31CircleForm
    exact (hv.fst.mul hw.snd |>.sub (hv.snd.mul hw.fst)).div_const _
  exact hA.matrix_det

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

#print axioms HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.cf31OriginalA8CompactPhaseCoefficient_continuousOn31
