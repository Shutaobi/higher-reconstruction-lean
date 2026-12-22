import HigherReconstruction.DiagonalSelectedTwActual
import HigherReconstruction.DiagonalSelectedTwOriginalRegular
import HigherReconstruction.DiagonalSelectedTwRightApplication

/- The selected point of the ACTUAL #10604 COSmany premise, in exactly
the narrow #6916 antecedent. No arbitrary fixed-table transport and no
additional SDR, strictification, or one-object envelope premise. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open ContactDescent.Small ContactDescent.Small.Bridge Moser.AffineZariski
open PointRecovery PointRecovery.Morita BRTV HHPrimitive HHPrimitive.Anchor
open ContactDescent.Small.SelectedCells HHBarMap BarTriangular BarVariation BarCoderivation
open ContactDescent.Small.SelectedCells.FiniteTw

variable {k h : Type} [Field k] [Field h] [CharZero k] [CharZero h]
  {I I' J J' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  [Fintype J] [Fintype J'] {R R' : Type} [CommRing R] [CommRing R']
  [_root_.Algebra k R] [_root_.Algebra k R'] [IsLocalRing R] [IsLocalRing R']
  {Z : Singularity k R} {W : Singularity k R'}
  {J₀ J₁ : ℤ → Type} [∀ n, Fintype (J₀ n)] [∀ n, Fintype (J₁ n)]

omit [CharZero h] in
/-- Choose the labelled full table from the original universal COS
unit only after giving it this very h-passage's all_rows. -/
theorem selectedCOSmany_wholeTable21
    (D : Split k I J) (E : Split k I' J')
    {r : Route W.supported Z.supported} {T : Z.supported.Obj}
    {a : Singularity.AtRegular (S:=Z) (S':=W) r D.normalized.cols E.normalized.cols T}
    (A : SplitRecord D.normalized.cols J₀) (B : SplitRecord E.normalized.cols J₁)
    {pre : Subfield k} (q : a.Taken A B pre h) (units : COSmany h) :
    ∃ L : Table.{0,0,0} h ShiftRows.Slot.{0},
      Nonempty (Composable.UnitData (Confine.grid L) q.p.all_rows) := by
  obtain ⟨C,objects,⟨un⟩⟩ := units q.p.all_rows
  exact ⟨C.dg.full objects,⟨Confine.data un⟩⟩

#print axioms selectedCOSmany_wholeTable21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end