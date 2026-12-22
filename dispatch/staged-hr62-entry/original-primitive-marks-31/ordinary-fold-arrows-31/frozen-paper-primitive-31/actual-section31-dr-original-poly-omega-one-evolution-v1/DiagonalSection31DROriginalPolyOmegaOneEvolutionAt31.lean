import HigherReconstruction.DiagonalSection31DROriginalOmegaOneEvolutionAt31
import HigherReconstruction.DiagonalSection31DROriginalOmegaOnePolyCoefficientSwap31
import HigherReconstruction.HRFormsActualOps

/-! The actual source degree-one equation uses the very same two old
compatible polynomial wires and the same finite Schouten quotient.
Only the source horizontal differential is zero. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.CompletedInterval (bracket)
open scoped TensorProduct
variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]

theorem nativePolyOmegaOne_evolutionAt31 (o : Weight.Labels I) (W : ℕ)
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    (A.curv (A.omegaWireCoords31 z) 1).val m = 0 ↔
      Polynomial.derivative.lTensor (Weight.Trunc k I W 1 m) (z.1.val m) =
        bracket (DR.Vectors.op o k W 1 0 m) (z.1.val m) (z.2.val m) := by
  intro A
  have hswap (x : (A.D 1).G m) (y : (A.D 0).G m) :
      A.B (-1) 0 m y x = A.B 0 (-1) m x y :=
    omegaPolyCoefficientSwap31 o W m x y
  have hR : A.B 0 (-1) m = DR.Vectors.op o k W 1 0 m := by
    change Weight.χ k 0 • DR.Vectors.op o k W 1 0 m = _
    rw [show Weight.χ k 0 = (1:k) by simp [Weight.χ], one_smul]
  have hD : A.δ (-1) m = (0 : (A.D 0).G m →ₗ[k] (A.D 1).G m) := rfl
  rw [A.omegaWireCoords_evolutionAt31 z m hswap,
    hD, hR, LinearMap.rTensor_zero, LinearMap.zero_apply, zero_add]

#print axioms nativePolyOmegaOne_evolutionAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
