import HigherReconstruction.DiagonalBRTVLiteralSelectedRosterCross21

/-! Use the original signed cellular construction with the two finite-roster
crosses. The two RawTw witnesses and their pushes are supplied, not chosen
again. This does not perform coefficient descent. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open HHPrimitive.Anchor.Local
open scoped Classical
set_option maxHeartbeats 480000
set_option synthInstance.maxHeartbeats 75000
set_option maxRecDepth 4500

variable {k : Type} [Field k] {I I' : Type}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {S : Singularity k R₀} {S' : Singularity k R₁}
  {b : I → P k I} {b' : I' → P k I'}
  {r : Route S'.supported S.supported} {T : S.supported.Obj}
  (h : AtRegular (S:=S) (S':=S') r b b' T)

variable {J J' : ℤ → Type} [∀ n, Fintype (J n)] [∀ n, Fintype (J' n)]
  (A : SplitRecord b J) (B : SplitRecord b' J')
  (M : Ops k h.rows.some.labels.Label)
  (D : NativeMiddle.RosterAnswers21 h.selectedPathRoster21)
  (F : ShiftRows.Native.Projection h.rows.some M)
  (hm : ShiftRows.Native.Shape h.rows.some M)

def rosterLeftSigned21 := h.leftSigned A M (h.leftCross_of_roster21 D F hm)

def rosterRightSigned21 := h.rightSigned B M (h.rightCross_of_roster21 D F hm)

variable {N : ℕ} (L : Layout ShiftRows.Slot.{0} N)
  (x : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originT 0 2)
  (y : ShiftRows.Native.RawTw h.rows.some L h.rows.some.labels.originE 1 3)

theorem selected_signed_of_roster21
    (layout : L.Chosen ShiftRows.orig h.rows.some.labels.originE h.rows.some.labels.originT) :
    h.Original A B M L (h.rawCells M F hm L x y)
      (h.rosterLeftSigned21 A M D F hm)
      ((h.rosterRightSigned21 B M D F hm).insertCells (h.rawCells M F hm L x y)) :=
  h.selected_signed A B M (h.leftCross_of_roster21 D F hm)
    (h.rightCross_of_roster21 D F hm) L (h.rawCells M F hm L x y)
    (F.objectwise hm) layout
    ((x.push F hm.minimal).diagram (y.push F hm.minimal))
    ((x.push F hm.minimal).valid (y.push F hm.minimal) hm.minimal)

#print axioms rosterLeftSigned21
#print axioms rosterRightSigned21
#print axioms selected_signed_of_roster21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end
