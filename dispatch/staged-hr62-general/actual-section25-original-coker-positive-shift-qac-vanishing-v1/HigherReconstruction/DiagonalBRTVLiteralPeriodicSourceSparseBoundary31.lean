import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceBounded31
import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceSliceDual31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutNegSparseBoundary31
import HigherReconstruction.DiagonalBRTVNativeShiftedStalkActiveLinearEquiv31

/-! The actual chain on the same original capped Coker source has its
native active row a boundary against a positive shifted coordinate
stalk. This is a raw statement before qAc. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian PointRecovery PointRecovery.Morita
open BoundedCoh SYStalk.StalkBounded
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)
variable {J : Type u}

theorem actualLiteralFreeSourceCappedSparseBoundary31 (hF : F ≠ 0) (j : ℕ) (h : j+1 < n)
    (P₀ : Coh R) (coord : P₀.M ≃ₗ[R] (J → R))
    (g : actualLiteralFreeSourceCapped31 s Q a initial n ⟶ nativeShift31 (object P₀) ((j : ℤ)+1)) :
    ActualNativeSparseChainRowBoundary31 g (Int.negSucc j) := by
  let T := actualLiteralFreeSourceRows31 s Q a initial
  let C := actualLiteralFreeSourceCap31 s Q a initial n
  let Y := nativeShift31 (object P₀) ((j : ℤ)+1)
  let e : Y.cochain.X (Int.negSucc j) ≃ₗ[R] (J → R) :=
    (actualNativeShiftedStalkActiveLinearEquiv31 P₀ j).trans coord
  exact actualNativeNegativeNatCutNegSparseBoundary31 T n C Y g j h
    (actualNativeShiftedStalkSparse31 P₀ ((j : ℤ)+1) (Int.negSucc (j+1)) (by omega))
    (actualLiteralFreeSliceDiff_dual31 s Q hF initial j e)

#print axioms actualLiteralFreeSourceCappedSparseBoundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
