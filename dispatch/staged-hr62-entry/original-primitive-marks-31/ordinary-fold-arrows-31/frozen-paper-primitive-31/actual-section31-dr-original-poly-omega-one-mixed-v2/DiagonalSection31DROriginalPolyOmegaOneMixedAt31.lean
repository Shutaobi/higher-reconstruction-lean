import HigherReconstruction.DiagonalSection31DROriginalOmegaOneCompletedWires31
import HigherReconstruction.HRFormsActualOps

/-! The two mixed form-degree-one summands of the *installed* source
curvature. Both use the original quotient bracket; the second wire
appears with its original negative dt₀ sign. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.OddRoof.DiscChart
open scoped TensorProduct

variable {k I : Type} [Field k] [DecidableEq I] [Fintype I] [CharZero k]
variable {o : Weight.Labels I} {W : ℕ}

theorem nativePolyOmegaOne_mixedAt31
    (z : DR.Vectors.chain k I W 1 × DR.Vectors.chain k I W 0) (m : ℕ) :
    let A := polyOps k o W
    let X := A.omegaWireCoords31 z
    let V := Weight.Trunc k I W 1 m
    let U := Weight.Trunc k I W 0 m
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    let y₁ := (Line.dpolyPiece31 k).lTensor U (-(z.2.val m))
    (A.term X 1 0).val m =
      HRForms.binary 1 (-1) 0 1 ((polyPair (k:=k) (o:=o) W 0 (-1)).raw m) x₀ y₁ ∧
    (A.term X 1 1).val m =
      HRForms.binary 1 0 1 0 ((polyPair (k:=k) (o:=o) W (-1) 0).raw m) y₁ x₀ := by
  intro A X V U x₀ y₁
  have h₀ : (X 0).val m = x₀ := A.omegaWireCoords_even_at31 z m
  have h₁ : (X 1).val m = y₁ := by
    change ((Line.oddWire31 k).toLinearMap.lTensor ((A.D 0).G m))
      (-(z.2.val m)) = _
    rfl
  constructor
  · change HRForms.binary 1 (-1) 0 1
      ((polyPair (k:=k) (o:=o) W 0 (-1)).raw m) ((X 0).val m) ((X 1).val m) = _
    rw [h₀, h₁]
  · change HRForms.binary 1 0 1 0
      ((polyPair (k:=k) (o:=o) W (-1) 0).raw m) ((X 1).val m) ((X 0).val m) = _
    rw [h₁, h₀]

#print axioms nativePolyOmegaOne_mixedAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
