import HigherReconstruction.DiagonalSection31DROriginalOmegaOneVerticalAt31
import HigherReconstruction.HRFormsActualOps

/-! The derivative of the original compatible polyvector Ω₁ wire,
on each of the unchanged finite cuts: its literal vertical curvature
row is d/dt of the degree-one polynomial, in the same dt₀ slot. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {o : Weight.Labels I} {W : ℕ}

theorem nativePolyOmegaOne_verticalAt31
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    ((polyOps k o W).vertical ((polyOps k o W).omegaWireCoords31 z) 1).val m =
      (Line.dpoly31 k).lTensor (Weight.Trunc k I W 1 m)
        (Polynomial.derivative.lTensor (Weight.Trunc k I W 1 m) (z.1.val m)) :=
  (polyOps k o W).omegaWireCoords_verticalAt31 z m

#print axioms nativePolyOmegaOne_verticalAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
