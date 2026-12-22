import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalPiece21

/-! The homogeneous reads of the same normalized block evaluation carry
the original degree-zero unit and ordered product.  The degree cast is
the one supplied to the original DGA product.  No chain condition is used. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

theorem nativeBlockEvalPiece_unit21 (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    nativeBlockEvalPiece21 Z j T st 0 (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).u = Y.u := by
  apply cornerTag_injective21 Y 0
  let Q := normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st
  let v := nativeBlockEval21 Z j T
  calc
    cornerTag21 Y 0 (nativeBlockEvalPiece21 Z j T st 0 Q.u) =
        v (normalizedCobDGARead21 (⟨0,j⟩ : Sigma J) st 0 Q.u) :=
      nativeBlockEvalPiece_tag21 Z j T st 0 Q.u
    _ = v 1 := congrArg (fun a => v a) (normalizedCobDGARead_unit21 (⟨0,j⟩ : Sigma J) st)
    _ = (1 : CornerTotal21 Y) := map_one v
    _ = cornerTag21 Y 0 Y.u := (cornerTag_unit21 Y).symm

theorem nativeBlockEvalPiece_mul21 (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m)
    {p q n : ℤ} (e : p+q=n)
    (x : (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X p)
    (y : (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X q) :
    nativeBlockEvalPiece21 Z j T st n ((normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).m e x y) =
      Y.m e (nativeBlockEvalPiece21 Z j T st p x)
        (nativeBlockEvalPiece21 Z j T st q y) := by
  apply cornerTag_injective21 Y n
  let Q := normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st
  let F (i : ℤ) : Q.c.X i →ₗ[k] Y.c.X i := nativeBlockEvalPiece21 Z j T st i
  let R (i : ℤ) : Q.c.X i →ₗ[k] NormalizedBlockAlgebra21 k (⟨0,j⟩ : Sigma J) :=
    normalizedCobDGARead21 (⟨0,j⟩ : Sigma J) st i
  let v := nativeBlockEval21 Z j T
  have h : R n (Q.m e x y) = R p x * R q y :=
    normalizedCobDGARead_mul21 (⟨0,j⟩ : Sigma J) st e x y
  calc
    cornerTag21 Y n (F n (Q.m e x y)) = v (R n (Q.m e x y)) :=
      nativeBlockEvalPiece_tag21 Z j T st n (Q.m e x y)
    _ = v (R p x * R q y) := congrArg (fun a => v a) h
    _ = v (R p x) * v (R q y) := map_mul v _ _
    _ = cornerTag21 Y p (F p x) * cornerTag21 Y q (F q y) :=
      congrArg₂ (fun a b : CornerTotal21 Y => a*b)
        (nativeBlockEvalPiece_tag21 Z j T st p x).symm
        (nativeBlockEvalPiece_tag21 Z j T st q y).symm
    _ = cornerTag21 Y n (Y.m e (F p x) (F q y)) :=
      cornerTag_mul21 Y e (F p x) (F q y)

#print axioms nativeBlockEvalPiece_unit21
#print axioms nativeBlockEvalPiece_mul21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
