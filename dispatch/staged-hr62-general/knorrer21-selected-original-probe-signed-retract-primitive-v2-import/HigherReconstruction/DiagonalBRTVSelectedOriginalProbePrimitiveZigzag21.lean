import HigherReconstruction.DiagonalSupportChart
import HigherReconstruction.HHBarCharHExtPolarFinite
import HigherReconstruction.HHBarCharHExtPolarInput
import HigherReconstruction.DiagonalEnhancementPrimitive
import HigherReconstruction.DiagonalFibreAdd

/-! Use the actual supplied right probe in the signed retract and in the
frozen primitive comparison. No new carried right probe is chosen. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.Split
open DiagonalMixed DiagonalDGA PointRecovery PointRecovery.Morita
open Axis.MatrixBar.FirstJet
universe u v w
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {D : Type v} {D' : Type w} [Fintype D] [Fintype D']

theorem primitiveZigzag_of_selectedOriginalProbe21
    (A : Split k I D) (B : Split k J D')
    (G : Route A.normalized.chart.geometry B.normalized.chart.geometry)
    (W : Potential k A.normalized.T) (V : B.normalized.chart.geometry.Obj)
    (hGV : G.carries
      ⟨A.normalized.chart.twist W,A.normalized.chart.twist_in_thick W⟩ V)
    (hV : PointRecovery.NullAt V.val) :
    PointRecovery.Retracts V.val (PointRecovery.point B.normalized.chart.hb) ∧
    Zigzag (A.normalized.blocks.ordinaryP A.normalized.ad (fun _ => false)).algebra
      (B.normalized.blocks.ordinaryP B.normalized.ad (fun _ => false)).algebra := by
  let C := A.normalized.chart
  let C' := B.normalized.chart
  let X : C.geometry.Obj := ⟨C.twist W,C.contains C.supported W⟩
  have hX : X = ⟨C.twist W,C.twist_in_thick W⟩ := Subtype.ext rfl
  have hcarry : G.carries X V :=
    Eq.mpr (congrArg (fun Y : C.geometry.Obj => G.carries Y V) hX) hGV
  have splitL : PointRecovery.Retracts V.val (PointRecovery.point C'.hb) :=
    PointRecovery.Fibre.retract C'.hb V.val C'.clean.2 hV
  have z := C.compare_on_supported C' A.normalized.blocks B.normalized.blocks
    C.supported G W A.normalized.normal B.normalized.normal V hcarry splitL
  have l := A.normalized.blocks.paperIso C.hb C.ad
  have r := B.normalized.blocks.paperIso C'.hb C'.ad
  exact ⟨splitL,(Zigzag.right l.arrow l.quasi).symm.trans
    (z.trans (Zigzag.right r.arrow r.quasi))⟩

#print axioms primitiveZigzag_of_selectedOriginalProbe21
end HigherReconstruction.Characteristic.K.HExt.Polar.Split
end
