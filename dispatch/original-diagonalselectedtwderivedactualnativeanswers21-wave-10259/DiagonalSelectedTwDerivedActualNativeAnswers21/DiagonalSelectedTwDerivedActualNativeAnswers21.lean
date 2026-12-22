import HigherReconstruction.DiagonalSelectedTwDerived
import HigherReconstruction.DiagonalSelectedTwActualSelectedTagged21

/-! The literal next step of the selected Derived comparison: use the
same paired Tagged rows to build the actual counted Taken witness.
No new choice of AtRegular, marked image, or middle family is made.
The subsequent CF and Dolgushev--Rogers comparisons are not used. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge
open PointRecovery PointRecovery.Morita BRTV HHPrimitive
open HHPrimitive.Anchor (Live)
open HHPrimitive.Anchor.Local (chosenBasis)
open HHPrimitive.Anchor.Local.NativeMiddle (LHAt specified)
open ResidueDual.Node.Chart (Equation Morse)
open ContactDescent.Small.SelectedCells ContactDescent.Small.SelectedCells.FiniteTw
open DiagonalOrdinary
open scoped Classical

variable {k h : Type} [Field k] [Field h] [CharZero k] [CharZero h] [Uncountable h]
  {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {R S : Type} [CommRing R] [CommRing S]
  [_root_.Algebra k R] [_root_.Algebra k S] [IsLocalRing R] [IsLocalRing S]
  {Z : Singularity k R} {W : Singularity k S}

theorem selected_actual_native_answers21
    (E : Equation k I R) (F : Equation k J S) (M : Morse k)
    (left : (E.split M).OperatorAt) (right : (F.split M).OperatorAt)
    (lh : ∀ Y : Live k, LHAt Y (chosenBasis Y)) (roots : Block.RootCondition h)
    (X : Singularity.Comparison (E.split M) (E.chart M) Z)
    (X' : Singularity.Comparison (F.split M) (F.chart M) W)
    (p : OnPerfect W.supported Z.supported) :
    ∃ (T : Z.supported.Obj)
      (a : Singularity.AtRegular (S:=Z) (S':=W)
        (p.descend (X'.eligible (F.split_nz M)) (X.eligible (E.split_nz M)))
        (E.split M).normalized.cols (F.split M).normalized.cols T)
      (mix : ShiftRows.Native.Tagged a.rows.some)
      (q : a.Taken ((E.split M).operatorRecord left) ((F.split M).operatorRecord right)
        (ContactDescent.Small.field (∅ : Set k)) h),
      q.original = ShiftRows.Native.operation a.rows.some mix.m := by
  obtain ⟨T,a,⟨mix⟩⟩ := X.selected_normalized_with_actual_nativeLH21 X'
    (E.split_nz M) (F.split_nz M) p
  obtain ⟨q, _, _, hq, _⟩ := a.with_answers
    ((E.split M).operatorRecord left) ((F.split M).operatorRecord right)
    (ContactDescent.Small.field ∅) (ContactDescent.Small.count Set.countable_empty)
    (Sequential.universal roots) (specified k lh) _ mix.projection mix.shape
  exact ⟨T,a,mix,q,hq⟩

#print axioms selected_actual_native_answers21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split.Direct.Small.Derived
end
