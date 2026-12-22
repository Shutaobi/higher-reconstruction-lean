import HigherReconstruction.DiagonalBRTVActualKoszulFoldIntegralShiftCarrier31

/-! The signed strict shift is intertwined on the exact finite-support Fold carrier: both the bounded-complex differential and the degree −1 epsilon action pick up the same original shift sign. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (n : ℤ)

theorem foldNativeShiftForward_d31 :
    (foldNativeShiftForward31 A n).comp (foldTotalD31 (A.nativeKoszulShift31 n)) =
      (degreeSign (P k I) n • foldTotalD31 A).comp (foldNativeShiftForward31 A n) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  let Y := A.nativeKoszulShift31 n
  change foldNativeShiftForward31 A n (foldTotalD31 Y (foldTotalIn31 Y i x)) =
    degreeSign (P k I) n • foldTotalD31 A (foldNativeShiftForward31 A n (foldTotalIn31 Y i x))
  rw [foldTotalD_on31 Y,foldNativeShiftForward_on31,foldNativeShiftForward_on31,foldTotalD_on31]
  let e : (i+n)+1=(i+1)+n := by omega
  change foldTotalIn31 A ((i+1)+n)
      (degreeSign (P k I) n • castComponent A.base e (A.base.cochain.d (i+n) x)) =
    degreeSign (P k I) n • foldTotalIn31 A ((i+n)+1) (A.base.cochain.d (i+n) x)
  rw [map_smul,foldTotalIn_cast31]

theorem foldNativeShiftForward_h31 :
    (foldNativeShiftForward31 A n).comp (foldTotalH31 (A.nativeKoszulShift31 n)) =
      (degreeSign (P k I) n • foldTotalH31 A).comp (foldNativeShiftForward31 A n) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  let Y := A.nativeKoszulShift31 n
  change foldNativeShiftForward31 A n (foldTotalH31 Y (foldTotalIn31 Y i x)) =
    degreeSign (P k I) n • foldTotalH31 A (foldNativeShiftForward31 A n (foldTotalIn31 Y i x))
  rw [foldTotalH_on31 Y,foldNativeShiftForward_on31,foldNativeShiftForward_on31,foldTotalH_on31]
  let e : target (i+n) (-1) = target i (-1)+n := by simp only [target_eq]; omega
  change foldTotalIn31 A (target i (-1)+n)
      (degreeSign (P k I) n • castComponent A.base e (A.action.h (i+n) x)) =
    degreeSign (P k I) n • foldTotalIn31 A (target (i+n) (-1)) (A.action.h (i+n) x)
  rw [map_smul,foldTotalIn_cast31]

#print axioms foldNativeShiftForward_d31
#print axioms foldNativeShiftForward_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
