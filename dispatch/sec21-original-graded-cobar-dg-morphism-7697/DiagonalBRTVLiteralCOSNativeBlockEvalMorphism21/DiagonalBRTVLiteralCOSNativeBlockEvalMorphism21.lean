import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalPieceComm21
import HigherReconstruction.DiagonalBRTVLiteralCOSNativeBlockEvalPieceAlgebra21

/-! Strict native one-object evaluation into the same coded target, in
the original +d convention. The singleton comparison with eta, the
two chosen envelope squares, and the mixed unit are separate. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap DiagonalTower
variable {k B : Type} [Field k] {J : ℤ → Type}
  {Y : DiagonalDGA.Algebra k} {m : Ops k (Sigma J)}
  {f : List (Sigma J) → Letters k B}
variable (Z : Code Y B) (j : J 0) (T : ToDG Z (⟨0,j⟩ : Sigma J) m f)

def nativeBlockEvalChain21 (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    Chain (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c Y.c where
  app := nativeBlockEvalPiece21 Z j T st
  comm := nativeBlockEvalPiece_comm21 Z j T st

def nativeBlockEvalMorphism21 (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) :
    DiagonalDGA.Morphism (RingHom.id k) (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st) Y where
  f := nativeBlockEvalChain21 Z j T st
  one := nativeBlockEvalPiece_unit21 Z j T st
  mul e x y := nativeBlockEvalPiece_mul21 Z j T st e x y

theorem nativeBlockEvalMorphism_app21
    (st : StrictMinimal (susp J) (⟨0,j⟩ : Sigma J) m) (n : ℤ)
    (x : (normalizedCobDGA21 (⟨0,j⟩ : Sigma J) st).c.X n) :
    (nativeBlockEvalMorphism21 Z j T st).f.app n x =
      nativeBlockEvalPiece21 Z j T st n x := rfl

#print axioms nativeBlockEvalChain21
#print axioms nativeBlockEvalMorphism21
#print axioms nativeBlockEvalMorphism_app21
end HigherReconstruction.ContactDescent.Small.SelectedCells.COSLift
end
