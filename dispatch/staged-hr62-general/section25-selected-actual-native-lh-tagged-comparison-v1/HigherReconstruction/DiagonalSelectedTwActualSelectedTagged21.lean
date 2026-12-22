import HigherReconstruction.KPPair
import HigherReconstruction.DiagonalShiftRowsSelectedLHActualObjectLH21

/-! The actual two selected objects, with the native transferred rows on
the very AtRegular witness chosen by the original supported comparison.
The old named transfer premise is discharged on precisely a.rows.some.
No field enlargement or fixed/odd Dolgushev--Rogers input is used here. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary
open PointRecovery PointRecovery.Morita HHPrimitive
open Axis.MatrixBar.FirstJet
open scoped Classical

universe w w'
variable {k : Type} [Field k] [CharZero k] {I I' : Type}
    [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
    [_root_.Algebra k R₀] [_root_.Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
    {S : Singularity k R₀} {S' : Singularity k R₁}
    {J : Type w} {J' : Type w'} [Fintype J] [Fintype J']
    {A : Split k I J} {B : Split k I' J'}
    {e : R₀ ≃ₐ[k] Hyp A.potential} {e' : R₁ ≃ₐ[k] Hyp B.potential}

/-- The same single original selection, retaining its route and both
marked ends. One Tagged transfer controls all four corners together. -/
theorem selected_normalized_with_actual_nativeLH21
    (U : Comparison A e S) (V : Comparison B e' S')
    (nz : A.potential ≠ 0) (nz' : B.potential ≠ 0)
    (p : OnPerfect S'.supported S.supported) :
    ∃ (T : S.supported.Obj)
      (a : AtRegular (S:=S) (S':=S')
        (p.descend (V.eligible nz') (U.eligible nz))
        A.normalized.cols B.normalized.cols T),
      Nonempty (ShiftRows.Native.Tagged a.rows.some) := by
  obtain ⟨T,a⟩ := U.selected_normalized V nz nz' p
  exact ⟨T,a,ShiftRows.Native.obtains a.rows.some
    (ShiftRows.Native.selectedLHActualObjectLH21 a.rows.some)⟩

#print axioms selected_normalized_with_actual_nativeLH21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.Comparison
end
