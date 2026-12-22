import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCompletedWires31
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
        (Polynomial.derivative.lTensor (Weight.Trunc k I W 1 m) (z.1.val m)) := by
  let A := polyOps k o W
  let X : A.Zero 1 := A.omegaWireCoords31 z
  let V := Weight.Trunc k I W 1 m
  have hwire : (X 0).val m = (Line.polyPiece31 k).lTensor V (z.1.val m) :=
    A.omegaWireCoords_even_at31 z m
  have hread : (A.read X 0).val m = (Line.poly31 k).toLinearMap.lTensor V (z.1.val m) := by
    change ((piece k 1 0).subtype.lTensor V) ((X 0).val m) = _
    rw [hwire]
    generalize z.1.val m = s
    induction s with
    | zero => simp only [map_zero]
    | add _ _ ha hb => simp only [map_add, ha, hb]
    | tmul a p =>
      rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul]
      rfl
  have hχ : Weight.χ k (0:ℤ) = 1 := by simp [Weight.χ]
  change Weight.χ k (0:ℤ) • (HRForms.d k 1).lTensor V ((A.read X 0).val m) = _
  rw [hχ, one_smul, hread]
  exact Line.vertical_even_tensor31 (z.1.val m)

#print axioms nativePolyOmegaOne_verticalAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
