import HigherReconstruction.DiagonalSection31CFOrderedA8Determinant31
import HigherReconstruction.HHAngularGraphGroundRows

/-! On the same interior chart, the actual wedge of the normalized
angle covectors evaluates to the same ordered A.8 determinant. This
is a tangent-form equality, not an integrability or Stokes assertion. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open Motion.Stokes.Configuration (cf31OrderedSlotEquiv)
open scoped BigOperators

theorem cf31AmbientNormalizedA8_rows_mulVec {b n : ℕ} (G : Graph b n)
    (x h : Chart ℝ b n) (e : Slot b n) :
    ((Matrix.of (fun i j =>
      printedCFAngleForm31 x (Pi.single j 1) (G.src i) (G.dst i) / (2 * Real.pi)) :
        Matrix (Slot b n) (Slot b n) ℝ).mulVec h) e =
    printedCFAngleForm31 x h (G.src e) (G.dst e) / (2 * Real.pi) := by
  have w := G.angle_apply x h e
  change (∑ j, (G.rows x e j) * h j) = form x h (G.src e) (G.dst e) at w
  change (∑ j, (printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e) /
    (2 * Real.pi)) * h j) = _
  simp only [printedCFAngleForm_eq31]
  calc
    _ = ∑ j, ((G.rows x e j) * h j) / (2 * Real.pi) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ac_rfl
    _ = (∑ j, (G.rows x e j) * h j) / (2 * Real.pi) := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = _ := by rw [w]

/-- Evaluate the normalized original edge wedge on the very same
ordered tangent columns. The coefficient is the alternating product
of the actual printed covectors, with the standard det convention. -/
def cf31NormalizedA8WedgeEval {b n : ℕ} (G : Graph b n) (x : Chart ℝ b n)
    (v : Slot b n → Chart ℝ b n) : ℝ :=
  (Matrix.of (fun e j => printedCFAngleForm31 x (v j) (G.src e) (G.dst e) /
    (2 * Real.pi)) : Matrix (Slot b n) (Slot b n) ℝ).det

theorem cf31NormalizedA8WedgeEval_eq {b n : ℕ} (G : Graph b n) (x : Chart ℝ b n)
    (v : Slot b n → Chart ℝ b n) :
    cf31NormalizedA8WedgeEval G x v =
      cf31AmbientNormalizedA8 G x * (Matrix.of v : Matrix (Slot b n) (Slot b n) ℝ).det := by
  let M : Matrix (Slot b n) (Slot b n) ℝ :=
    Matrix.of (fun e j => printedCFAngleForm31 x (Pi.single j 1) (G.src e) (G.dst e) /
      (2 * Real.pi))
  have e : (Matrix.of (fun i j => printedCFAngleForm31 x (v j) (G.src i) (G.dst i) /
      (2 * Real.pi)) : Matrix (Slot b n) (Slot b n) ℝ) =
      M * (Matrix.of v : Matrix (Slot b n) (Slot b n) ℝ).transpose := by
    ext i j
    change _ = M.mulVec (v j) i
    exact (cf31AmbientNormalizedA8_rows_mulVec G x (v j) i).symm
  unfold cf31NormalizedA8WedgeEval cf31AmbientNormalizedA8
  rw [e, Matrix.det_mul, Matrix.det_transpose]
  rfl

#print axioms cf31AmbientNormalizedA8_rows_mulVec
#print axioms cf31NormalizedA8WedgeEval_eq
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
