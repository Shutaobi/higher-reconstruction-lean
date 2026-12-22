import HigherReconstruction.DiagonalBRTVNativeKoszulFoldTotal31
import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31

/-! Reindex the original Fold direct sum of a signed native integral shift; both maps are actual finite-support component insertions, not a replacement factor. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (n : ℤ)

def foldNativeShiftForward31 :
    foldTotalCarrier31 (A.nativeKoszulShift31 n) →ₗ[P k I] foldTotalCarrier31 A :=
  DirectSum.toModule (P k I) ℤ _ fun i => foldTotalIn31 A (i+n)

def foldNativeShiftBackIndex31 (i : ℤ) : i=(i-n)+n := by omega

def foldNativeShiftBack31 :
    foldTotalCarrier31 A →ₗ[P k I] foldTotalCarrier31 (A.nativeKoszulShift31 n) :=
  DirectSum.toModule (P k I) ℤ _ fun i =>
    (foldTotalIn31 (A.nativeKoszulShift31 n) (i-n)).comp (castComponent A.base (foldNativeShiftBackIndex31 n i))

theorem foldNativeShiftForward_on31 (i : ℤ) (x : A.base.cochain.X (i+n)) :
    foldNativeShiftForward31 A n (foldTotalIn31 (A.nativeKoszulShift31 n) i x) = foldTotalIn31 A (i+n) x :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X (j+n))
    (φ:=fun j => foldTotalIn31 A (j+n)) i x

theorem foldNativeShiftBack_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldNativeShiftBack31 A n (foldTotalIn31 A i x) =
      foldTotalIn31 (A.nativeKoszulShift31 n) (i-n) (castComponent A.base (foldNativeShiftBackIndex31 n i) x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 (A.nativeKoszulShift31 n) (j-n)).comp
      (castComponent A.base (foldNativeShiftBackIndex31 n j))) i x

theorem foldNativeShiftBackForward31 :
    (foldNativeShiftBack31 A n).comp (foldNativeShiftForward31 A n) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  let Y := A.nativeKoszulShift31 n
  change foldNativeShiftBack31 A n (foldNativeShiftForward31 A n (foldTotalIn31 Y i x)) = foldTotalIn31 Y i x
  rw [foldNativeShiftForward_on31,foldNativeShiftBack_on31]
  let e : (i+n)-n=i := by omega
  rw [← foldTotalIn_cast31 Y e (castComponent A.base (foldNativeShiftBackIndex31 n (i+n)) x)]
  apply congrArg (foldTotalIn31 Y i)
  change castComponent (nativeShift31 A.base n) e
      (castComponent A.base (foldNativeShiftBackIndex31 n (i+n)) x) = x
  rw [nativeShift31_cast]
  exact castComponent_trans A.base (foldNativeShiftBackIndex31 n (i+n))
    (congrArg (fun j : ℤ => j+n) e) x

theorem foldNativeShiftForwardBack31 :
    (foldNativeShiftForward31 A n).comp (foldNativeShiftBack31 A n) = LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldNativeShiftForward31 A n (foldNativeShiftBack31 A n (foldTotalIn31 A i x)) = foldTotalIn31 A i x
  rw [foldNativeShiftBack_on31,foldNativeShiftForward_on31]
  exact foldTotalIn_cast31 A (foldNativeShiftBackIndex31 n i) x

def foldNativeShiftEquiv31 :
    foldTotalCarrier31 (A.nativeKoszulShift31 n) ≃ₗ[P k I] foldTotalCarrier31 A where
  toLinearMap := foldNativeShiftForward31 A n
  invFun := foldNativeShiftBack31 A n
  left_inv x := LinearMap.congr_fun (foldNativeShiftBackForward31 A n) x
  right_inv x := LinearMap.congr_fun (foldNativeShiftForwardBack31 A n) x

#print axioms foldNativeShiftForward_on31
#print axioms foldNativeShiftBack_on31
#print axioms foldNativeShiftBackForward31
#print axioms foldNativeShiftForwardBack31
#print axioms foldNativeShiftEquiv31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
