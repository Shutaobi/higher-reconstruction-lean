import HigherReconstruction.DiagonalBRTVActualKoszulFoldIntegralShiftCarrier31
import HigherReconstruction.DiagonalBRTVNativeKoszulFoldParity31

/-! The native integer shift reindexing acts on the original Fold parity projectors by precisely n mod 2, including the actual period-two invariant grading. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F) (n : ℤ)

theorem foldNativeShiftForward_parity31 (p q : ℤ) (e : q%2=(p+n)%2) :
    (foldNativeShiftForward31 A n).comp (foldParityProject31 (A.nativeKoszulShift31 n) p) =
      (foldParityProject31 A q).comp (foldNativeShiftForward31 A n) := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  let Y := A.nativeKoszulShift31 n
  change foldNativeShiftForward31 A n (foldParityProject31 Y p (foldTotalIn31 Y i x)) =
    foldParityProject31 A q (foldNativeShiftForward31 A n (foldTotalIn31 Y i x))
  rw [foldParityProject_on31,foldNativeShiftForward_on31,foldParityProject_on31]
  by_cases hi : i%2=p%2
  · have hj : (i+n)%2=q%2 := by omega
    rw [if_pos hi,if_pos hj,foldNativeShiftForward_on31]
  · have hj : (i+n)%2≠q%2 := by omega
    rw [if_neg hi,if_neg hj,map_zero]

#print axioms foldNativeShiftForward_parity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
