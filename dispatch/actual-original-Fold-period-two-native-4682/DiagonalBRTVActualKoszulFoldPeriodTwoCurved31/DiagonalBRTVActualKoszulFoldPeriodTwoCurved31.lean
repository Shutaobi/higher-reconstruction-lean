import HigherReconstruction.DiagonalBRTVActualKoszulFoldIntegralShiftOperator31
import HigherReconstruction.DiagonalBRTVActualKoszulFoldIntegralShiftParity31

/-! Under the original period-two reindexing the exact curved
Fold operator and both parity projectors are intertwined. Both
directions use the same inverse carrier reindexing, not choices
of unrelated two-periodic factors or of underlying vector spaces. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

theorem foldNativeShiftPeriodForward_closed31 :
    (foldTotalCurved31 A).comp (foldNativeShiftForward31 A 2) =
      (foldNativeShiftForward31 A 2).comp (foldTotalCurved31 (A.nativeKoszulShift31 2)) := by
  have hd := foldNativeShiftForward_d31 A 2
  have hh := foldNativeShiftForward_h31 A 2
  have hs : degreeSign (P k I) 2 = 1 := by simp [degreeSign]
  rw [hs,one_smul] at hd hh
  simp only [foldTotalCurved31,LinearMap.add_comp,LinearMap.comp_add]
  exact congrArg₂ (fun a b => a+b) hd.symm hh.symm

theorem foldNativeShiftPeriodForward_parity31 (p : ℤ) :
    (foldParityProject31 A p).comp (foldNativeShiftForward31 A 2) =
      (foldNativeShiftForward31 A 2).comp (foldParityProject31 (A.nativeKoszulShift31 2) p) :=
  (foldNativeShiftForward_parity31 A 2 p p (by omega)).symm

theorem foldNativeShiftPeriodBack_closed31 :
    (foldTotalCurved31 (A.nativeKoszulShift31 2)).comp (foldNativeShiftBack31 A 2) =
      (foldNativeShiftBack31 A 2).comp (foldTotalCurved31 A) := by
  let Y := A.nativeKoszulShift31 2
  let u := foldNativeShiftForward31 A (2:ℤ)
  let v := foldNativeShiftBack31 A (2:ℤ)
  have hu (x : foldTotalCarrier31 A) : u (v x) = x :=
    LinearMap.congr_fun (foldNativeShiftForwardBack31 A 2) x
  apply LinearMap.ext
  intro x
  apply (foldNativeShiftEquiv31 A 2).injective
  change u (foldTotalCurved31 Y (v x)) = u (v (foldTotalCurved31 A x))
  have he : foldTotalCurved31 A (u (v x)) = u (foldTotalCurved31 Y (v x)) :=
    LinearMap.congr_fun (foldNativeShiftPeriodForward_closed31 A) (v x)
  exact he.symm.trans ((congrArg (foldTotalCurved31 A) (hu x)).trans (hu (foldTotalCurved31 A x)).symm)

theorem foldNativeShiftPeriodBack_parity31 (p : ℤ) :
    (foldParityProject31 (A.nativeKoszulShift31 2) p).comp (foldNativeShiftBack31 A 2) =
      (foldNativeShiftBack31 A 2).comp (foldParityProject31 A p) := by
  let Y := A.nativeKoszulShift31 2
  let u := foldNativeShiftForward31 A (2:ℤ)
  let v := foldNativeShiftBack31 A (2:ℤ)
  have hu (x : foldTotalCarrier31 A) : u (v x) = x :=
    LinearMap.congr_fun (foldNativeShiftForwardBack31 A 2) x
  apply LinearMap.ext
  intro x
  apply (foldNativeShiftEquiv31 A 2).injective
  change u (foldParityProject31 Y p (v x)) = u (v (foldParityProject31 A p x))
  have he : foldParityProject31 A p (u (v x)) = u (foldParityProject31 Y p (v x)) :=
    LinearMap.congr_fun (foldNativeShiftPeriodForward_parity31 A p) (v x)
  exact he.symm.trans ((congrArg (foldParityProject31 A p) (hu x)).trans (hu (foldParityProject31 A p x)).symm)

#print axioms foldNativeShiftPeriodForward_closed31
#print axioms foldNativeShiftPeriodForward_parity31
#print axioms foldNativeShiftPeriodBack_closed31
#print axioms foldNativeShiftPeriodBack_parity31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
