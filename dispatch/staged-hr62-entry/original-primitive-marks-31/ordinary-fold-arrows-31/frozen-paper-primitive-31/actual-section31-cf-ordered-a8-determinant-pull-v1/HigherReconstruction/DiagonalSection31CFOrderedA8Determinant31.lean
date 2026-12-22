import HigherReconstruction.DiagonalSection31CFOrderedRealChartMeasure31
import HigherReconstruction.DiagonalSection31CFActualOpenA8IntegrableRead31

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open MeasureTheory
open Motion.Stokes.Configuration (cf31OrderedSlotEquiv)

/-- Both axes use the one published coordinate enumeration.  Reordering
the numerical coordinate space in this way does not reselect an
edge-operator order and adds no independent orientation sign. -/
def cf31OrderedA8Matrix {b n : ℕ} (G : Graph b n) (y : Fin (2*b+n) → ℝ) :
    Matrix (Fin (2*b+n)) (Fin (2*b+n)) ℝ :=
  Matrix.reindex (cf31OrderedSlotEquiv b n) (cf31OrderedSlotEquiv b n)
    (Matrix.of (fun e j =>
      printedCFAngleForm31 ((cf31OrderedChartRead b n).symm y) (Pi.single j 1) (G.src e) (G.dst e)
        / (2 * Real.pi)))

theorem cf31OrderedA8Matrix_det {b n : ℕ} (G : Graph b n) (x : Chart ℝ b n) :
    (cf31OrderedA8Matrix G (cf31OrderedChartRead b n x)).det = cf31AmbientNormalizedA8 G x := by
  rw [cf31OrderedA8Matrix, (cf31OrderedChartRead b n).symm_apply_apply, Matrix.det_reindex_self]
  rfl

theorem cf31OrderedA8Matrix_det_open {b n : ℕ} (G : Graph b n) (x : OpenChart ℝ b n) :
    (cf31OrderedA8Matrix G (cf31OrderedChartRead b n x.val)).det =
      printedCFPerEdgeNormalizedDensity31 (2 * Real.pi) G x :=
  (cf31OrderedA8Matrix_det G x.val).trans (cf31AmbientNormalizedA8_pull G x)

#print axioms cf31OrderedA8Matrix_det
#print axioms cf31OrderedA8Matrix_det_open
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end
