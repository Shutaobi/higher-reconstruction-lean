import HigherReconstruction.DiagonalBRTVLiteralPeriodicSourceAug31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutExact31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatCutAugExact31
import HigherReconstruction.DiagonalBRTVNativeNegativeNatAugQuasi31

/-! The actual same-Coker cap makes the already defined native
augmentation quasi. This does not assert that the brutal cut is quasi
or that the Coker cap is projective. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian PointRecovery PointRecovery.Morita BoundedCoh DiagonalTower
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R] [Fintype I] {F : P k I}
variable (s : Fibre k R F) (Q : Z2.Factor (P k I) F) (a : Affine F) (initial : Bool) (n : ℕ)

private theorem actualLiteralFreeSourceCap_preimage31 (j : ℕ) (e : j+1 = n)
    (x : ((actualLiteralFreeSourceRows31 s Q a initial).term (j+1)).M)
    (hx : (actualLiteralFreeSourceRows31 s Q a initial).d j x = 0) :
    ∃ y : (actualLiteralFreeSourceCap31 s Q a initial n).extra.M,
      actualNativeNegativeCohCast31 (congrArg (actualLiteralFreeSourceRows31 s Q a initial).term e).symm
        ((actualLiteralFreeSourceCap31 s Q a initial n).into y) = x := by
  subst n
  exact (actualLiteralFreeSliceCap_exact31 s Q initial (j+1) x).mp
    ((actualLiteralFreeSliceDiff_zero_iff_proj31 s Q a initial j x).mp hx)

private theorem actualLiteralFreeSourceCap_zeroPreimage31 (e : (0 : ℕ) = n)
    (x : ((actualLiteralFreeSourceRows31 s Q a initial).term 0).M)
    (hx : actualLiteralFreeSliceProj31 s Q initial 0 x = 0) :
    ∃ y : (actualLiteralFreeSourceCap31 s Q a initial n).extra.M,
      actualNativeNegativeCohCast31 (congrArg (actualLiteralFreeSourceRows31 s Q a initial).term e).symm
        ((actualLiteralFreeSourceCap31 s Q a initial n).into y) = x := by
  subst n
  exact (actualLiteralFreeSliceCap_exact31 s Q initial 0 x).mp hx

theorem actualLiteralFreeSourceCappedAug_quasi31 :
    Quasi (actualLiteralFreeSourceCappedAug31 s Q a initial n) := by
  let T := actualLiteralFreeSourceRows31 s Q a initial
  let C := actualLiteralFreeSourceCap31 s Q a initial n
  let M := actualLiteralConnectingCokerAt31 s Q initial 0
  let b := actualLiteralFreeSliceProj31 s Q initial 0
  have hS := actualNativeNegativeNatCutAugZero_surjective31 T n C M b
    (actualLiteralFreeSliceProj_surjective31 s Q initial 0)
  have hK := actualNativeNegativeNatCutAugZero_preimage31 T n C M b
    (fun x => (actualLiteralFreeSliceAug_exact31 s Q initial x).mp)
    (actualLiteralFreeSourceCap_zeroPreimage31 s Q a initial n)
  have hN := actualNativeNegativeNatCutRows_exact31 T n C
    (fun j x => (actualLiteralFreeSliceDiff_exact31 s Q a initial j x).mp)
    (actualLiteralFreeSliceCap_injective31 s Q a initial n)
    (actualLiteralFreeSourceCap_preimage31 s Q a initial n)
  exact actualNativeNegativeNatAug_quasi31 (actualNativeNegativeNatCutRows31 T n C) M
    (actualNativeNegativeNatCutAugZero31 T n C M b)
    (actualNativeNegativeNatCutAugD_zero31 T n C M b (actualLiteralFreeSourceAug_interior_zero31 s Q a initial)
      (actualLiteralFreeSourceAug_cap_zero31 s Q a initial n))
    hS hK hN

#print axioms actualLiteralFreeSourceCappedAug_quasi31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
