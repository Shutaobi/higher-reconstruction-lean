import HigherReconstruction.DiagonalSection31CFOriginalA5OrderedArcFDeriv31
import HigherReconstruction.HRMarkedCFOriginalCodimWedgeOrderedMatrix31

/-! The same original A.5 exterior coefficient, with direction rows and
the exact existing edge enumeration as columns. Uniformly dividing
each pulled-back circle form by 2π gives precisely the old unnormalized
wedge coefficient divided by (2π)^(number of actual edges). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open Star.FaceCensus

variable {b n : ℕ}

def cf31OriginalA5AngularPullbackMatrix31 (G : Codim b n)
    (x : OpenChart ℝ b n) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (w : Fin G.arcs.card → Chart ℝ b n) :
    Matrix (Fin G.arcs.card) (Fin G.arcs.card) ℝ :=
  Matrix.of fun j i =>
    cf31CircleForm (cf31PrintedCodimArcPhase31 x.val (edges i))
      (fderiv ℝ (fun z => cf31PrintedCodimArcPhase31 z (edges i)) x.val (w j)) /
        (2 * Real.pi)

theorem cf31OriginalA5AngularPullbackMatrix_read31 (G : Codim b n)
    (x : OpenChart ℝ b n) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (w : Fin G.arcs.card → Chart ℝ b n) :
    cf31OriginalA5AngularPullbackMatrix31 G x edges w =
      (2 * Real.pi)⁻¹ • cfOriginalCodimWedgeMatrix31 G x.val edges w := by
  ext j i
  change cf31CircleForm (cf31PrintedCodimArcPhase31 x.val (edges i))
      (fderiv ℝ (fun z => cf31PrintedCodimArcPhase31 z (edges i)) x.val (w j)) /
        (2 * Real.pi) =
    (2 * Real.pi)⁻¹ * form x.val (w j) (edges i).val.1 (edges i).val.2
  rw [cf31PrintedCodimArcPhase_fderivCircle31,
    printedCFAngleForm_eq31, div_eq_mul_inv, mul_comm]

theorem cf31OriginalA5AngularPullbackWedge_read31 (G : Codim b n)
    (x : OpenChart ℝ b n) (edges : Fin G.arcs.card ≃ ↥G.arcs)
    (w : Fin G.arcs.card → Chart ℝ b n) :
    (cf31OriginalA5AngularPullbackMatrix31 G x edges w).det =
      (cfOriginalCodimWedgeMatrix31 G x.val edges w).det / (2 * Real.pi) ^ G.arcs.card := by
  rw [cf31OriginalA5AngularPullbackMatrix_read31, Matrix.det_smul,
    Fintype.card_fin, inv_pow, div_eq_mul_inv, mul_comm]

#print axioms cf31OriginalA5AngularPullbackMatrix_read31
#print axioms cf31OriginalA5AngularPullbackWedge_read31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
end
