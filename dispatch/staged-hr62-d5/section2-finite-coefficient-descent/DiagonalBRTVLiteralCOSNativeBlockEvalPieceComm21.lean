import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalLinearD21

/-! Read the verified original total differential square in each native
integer piece of the same source and target. This uses the injectivity
of the actual target tag, not an identification of different corners. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEvalPiece_comm21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m)
    (n : ℤ) (x : (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X n) :
    Y.c.d n (nativeBlockEvalPiece21 Z j T st n x) =
      nativeBlockEvalPiece21 Z j T st (n+1)
        ((normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.d n x) := by
  apply cornerTag_injective21 Y (n+1)
  let u : Sigma J := ⟨0,j⟩
  let Q := normalizedCobDGA21 u st
  let F := nativeBlockEvalPiece21 Z j T st
  let R := normalizedCobDGARead21 u st
  let E := nativeBlockEval21 Z j T
  let D := cornerTotalDifferential21 Y
  calc
    cornerTag21 Y (n+1) (Y.c.d n (F n x)) = D (cornerTag21 Y n (F n x)) :=
      (cornerTotalDifferential_tag21 Y n (F n x)).symm
    _ = D (E (R n x)) := congrArg D (nativeBlockEvalPiece_tag21 Z j T st n x)
    _ = E (normalizedCobDifferential21 u st (R n x)) :=
      (nativeBlockEval_differential21 Z j T st (R n x)).symm
    _ = E (R (n+1) (Q.c.d n x)) := congrArg E (normalizedCobDGARead_d21 u st n x).symm
    _ = cornerTag21 Y (n+1) (F (n+1) (Q.c.d n x)) :=
      (nativeBlockEvalPiece_tag21 Z j T st (n+1) (Q.c.d n x)).symm

#print axioms nativeBlockEvalPiece_comm21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
