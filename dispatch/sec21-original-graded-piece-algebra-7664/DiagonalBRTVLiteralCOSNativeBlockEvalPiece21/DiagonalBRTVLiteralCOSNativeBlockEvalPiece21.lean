import HigherReconstruction.DiagonalBRTVLiteralCOSCornerCoordinate21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalGrade21
import HigherReconstruction.DiagonalBRTVLiteralCOSNormalizedCobarDGARead21

/-! The homogeneous read of the original block evaluator.  We use the
nth coordinate of its same finite-support target corner, and verify
that the original tag recovers the evaluation.  No chain condition is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}

private theorem nativeBlockEval_retag_range21 (n : ℤ) (v : CornerTotal21 Y)
    (hv : v ∈ LinearMap.range (cornerTag21 Y n)) :
    cornerTag21 Y n (cornerCoordinate21 Y n v) = v := by
  obtain ⟨y,rfl⟩ := hv
  exact congrArg (cornerTag21 Y n) (cornerCoordinate_tag21 Y n y)

variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

def nativeBlockEvalPiece21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ) :
    (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X n →ₗ[k] Y.c.X n :=
  (cornerCoordinate21 Y n).comp ((nativeBlockEval21 Z j T).toLinearMap.comp
    (normalizedCobDGARead21 (⟨0,j⟩ : Sigma J) st n))

theorem nativeBlockEvalPiece_tag21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ)
    (x : (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X n) :
    cornerTag21 Y n (nativeBlockEvalPiece21 Z j T st n x) =
      nativeBlockEval21 Z j T (normalizedCobDGARead21 (⟨0,j⟩ : Sigma J) st n x) := by
  let u : Sigma J := ⟨0,j⟩
  let x' : normalizedCobIntegralPiece21 k u n := x
  let v := nativeBlockEval21 Z j T (normalizedCobDGARead21 u st n x)
  have hr : normalizedCobDGARead21 u st n x = x'.val := rfl
  have hv : v ∈ LinearMap.range (cornerTag21 Y n) := by
    change nativeBlockEval21 Z j T (normalizedCobDGARead21 u st n x) ∈ _
    rw [hr]
    exact nativeBlockEval_integral_range21 Z j T n x'
  change cornerTag21 Y n (cornerCoordinate21 Y n v) = v
  exact nativeBlockEval_retag_range21 n v hv

#print axioms nativeBlockEvalPiece21
#print axioms nativeBlockEvalPiece_tag21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
