import HigherReconstruction.DiagonalSection31DROriginalOmegaOneMixedAt31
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
    let x₀ := (Line.polyPiece31 k).lTensor V (z.1.val m)
    let y₁ := (A.D 0).omegaSignedOddAt31 z.2 m
    (A.term X 1 0).val m =
      HRForms.binary 1 (-1) 0 1 ((polyPair (k:=k) (o:=o) W 0 (-1)).raw m) x₀ y₁ ∧
    (A.term X 1 1).val m =
      HRForms.binary 1 0 1 0 ((polyPair (k:=k) (o:=o) W (-1) 0).raw m) y₁ x₀ :=
  (polyOps k o W).omegaWireCoords_mixedAt31 z m

#print axioms nativePolyOmegaOne_mixedAt31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
