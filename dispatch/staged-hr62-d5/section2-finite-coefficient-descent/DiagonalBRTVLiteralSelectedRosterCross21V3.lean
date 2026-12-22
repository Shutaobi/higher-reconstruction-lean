import HigherReconstruction.DiagonalBRTVLiteralLocalRosterWalk21

/-! Cross the actual two original paths using one finite roster of
strictly unital answers, with the original entry and exit frames. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SplitRecord
open BarTriangular BarCoderivation BarVariation BarDesuspension BarMarked HHBarMap
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses
open Characteristic.K Characteristic.K.Axis.Residual PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor HHPrimitive.Anchor.Local HHBarMap.DGSide Native
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 4200

variable {k I : Type} [Field k] [Fintype I] {b : I → P k I}
  (live : Nontrivial (COS.H (Assemble.dg (HExt.model b false)) 0))
local notation "V" => (SplitRecord.origin (b:=b) live)

def cross_of_roster21 {Y : Live k} {Q : Frame Y}
    (p : COS.Zigzag (Assemble.dg (HExt.model b false)) Y.val)
    {R : Coordinates Y} (v : PlusDown R Q)
    (T : Finset (COS.AlgebraDG k)) (D : NativeMiddle.RosterAnswers21 T)
    (hp : NativeMiddle.dgPathRoster21 p ⊆ T) : Cross (b:=b) live Q p := by
  let O : Live k := V
  have hx : O.val ∈ T := hp (NativeMiddle.dgPathRoster_start21 p)
  have hy : Y.val ∈ T := hp (NativeMiddle.dgPathRoster_stop21 p)
  exact ⟨NativeMiddle.rosterFrame21 T D,
    NativeMiddle.walk_of_roster21 T D p live hp Y.property,
    chosenBasis O, R, NativeMiddle.rosterDown21 T D O hx,
    (NativeMiddle.rosterUp21 T D Y hy).reindex R, v⟩

#print axioms cross_of_roster21
end HigherReconstruction.ContactDescent.Small.SplitRecord
end

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
open FormalDiagonalHessian PointRecovery PointRecovery.Morita HHPrimitive
open HHPrimitive.Anchor BarTriangular BarVariation BarCoderivation HHBarMap
open ContactDescent.Small ContactDescent.Small.SelectedCells
open HHPrimitive.Anchor.Local
open scoped Classical
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 65000
set_option maxRecDepth 4200

variable {k : Type} [Field k] {I I' : Type}
  [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
  {R₀ R₁ : Type} [CommRing R₀] [CommRing R₁]
  [Algebra k R₀] [Algebra k R₁] [IsLocalRing R₀] [IsLocalRing R₁]
  {S : Singularity k R₀} {S' : Singularity k R₁}
  {b : I → P k I} {b' : I' → P k I'}
  {r : Route S'.supported S.supported} {T : S.supported.Obj}
  (h : AtRegular (S:=S) (S':=S') r b b' T)

def selectedPathRoster21 : Finset (COS.AlgebraDG k) :=
  NativeMiddle.dgPathRoster21 h.path₀ ∪ NativeMiddle.dgPathRoster21 h.path₁

theorem selectedPathRoster_left21 :
    NativeMiddle.dgPathRoster21 h.path₀ ⊆ h.selectedPathRoster21 := by
  intro Z hz
  exact Finset.mem_union.mpr (Or.inl hz)

theorem selectedPathRoster_right21 :
    NativeMiddle.dgPathRoster21 h.path₁ ⊆ h.selectedPathRoster21 := by
  intro Z hz
  exact Finset.mem_union.mpr (Or.inr hz)

variable {M : Ops k h.rows.some.labels.Label}
  (D : NativeMiddle.RosterAnswers21 h.selectedPathRoster21)
  (F : ShiftRows.Native.Projection h.rows.some M)
  (hm : ShiftRows.Native.Shape h.rows.some M)

def leftCross_of_roster21 :=
  SplitRecord.cross_of_roster21 (b:=b) h.live.1 h.path₀
    (F.down h.rows.some.labels.originE (F.objectwise hm))
    h.selectedPathRoster21 D h.selectedPathRoster_left21

def rightCross_of_roster21 :=
  SplitRecord.cross_of_roster21 (b:=b') h.live.2 h.path₁
    (F.down h.rows.some.labels.originT (F.objectwise hm))
    h.selectedPathRoster21 D h.selectedPathRoster_right21

#print axioms selectedPathRoster21
#print axioms selectedPathRoster_left21
#print axioms selectedPathRoster_right21
#print axioms leftCross_of_roster21
#print axioms rightCross_of_roster21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Singularity.AtRegular
end
