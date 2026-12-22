import HigherReconstruction.DiagonalBRTVNativeKoszulFoldFiniteMF31
import HigherReconstruction.DiagonalBRTVFormalProj

/-! Finite bases of the literal parity images of the same total Fold.
No alternative carrier is introduced: the formal power series local-ring
finite-projective theorem is used on each actual parity summand. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I] {F : P k I}

abbrev foldFramedIndex31 (A : KoszulBounded31 F) (p : ℤ) :=
  Fin (Module.finrank (P k I) (foldParityRange31 A p))

def foldFramedBasis31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) (p : ℤ) :
    Module.Basis (foldFramedIndex31 A p) (P k I) (foldParityRange31 A p) := by
  letI : Module.Finite (P k I) (foldParityRange31 A p) :=
    foldParityRange_finite31 A p
  letI : Module.Projective (P k I) (foldParityRange31 A p) :=
    foldParityRange_projective31 A p hA
  letI : Module.Free (P k I) (foldParityRange31 A p) :=
    Z2.Plane.projective (k:=k) (I:=I) (M:=foldParityRange31 A p)
  exact Module.finBasis (P k I) (foldParityRange31 A p)

/-- The exact finite matrix of the already constructed folded factorization. -/
def foldFramedFactor31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    Z2.Factor (P k I) F :=
  (foldTotalFiniteMF31 A hA).framed (foldFramedBasis31 A hA 0) (foldFramedBasis31 A hA 1)

theorem foldFramedFactor_blocks31 (A : KoszulBounded31 F)
    (hA : ∀ i, Module.Projective (P k I) (A.base.cochain.X i)) :
    (foldFramedFactor31 A hA).D =
      (foldTotalFiniteMF31 A hA).blocks
        (foldFramedBasis31 A hA 0) (foldFramedBasis31 A hA 1) := rfl

#print axioms foldFramedBasis31
#print axioms foldFramedFactor31
#print axioms foldFramedFactor_blocks31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
