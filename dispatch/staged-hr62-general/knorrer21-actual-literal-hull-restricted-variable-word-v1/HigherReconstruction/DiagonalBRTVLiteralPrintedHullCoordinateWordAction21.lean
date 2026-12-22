import HigherReconstruction.DiagonalBRTVLiteralPrintedHullCoordinateWord21
import HigherReconstruction.DiagonalWalkTransfer

/-! The actual same supported scalar word represents the previously
read full-Hull center, and a genuine Hochschild full restriction sends
the original whole scalar class to its class in degree -1. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

theorem literalPrintedHullCoordinateWord_act21 (hb : Splits F b)
    (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (H : Hoch.Model (literalPrintedCoordinateHull21 hb).dg) (i : I) :
    H.reading.act (H.cls (literalPrintedHullCoordinateWord21 hb i)) =
      literalPrintedCoordinateHullCenter21 M hb i := by
  let c := literalPrintedHullCoordinateWord21 hb i
  apply Table.Center.ext
  intro Q
  have h : (H.reading.act (H.cls c)).val Q = Table.degreeZero (c.jet.z Q) :=
    H.reading.value ⟨c⟩ Q
  change (H.reading.act (H.cls c)).val Q = (literalTargetCoordinateCenter21 M i).val Q.val
  rw [h,literalTargetCoordinateCenter_read21]
  exact congrArg (fun x : (literalTargetCoordinateTable21 F).ZMap Q.val Q.val 0 => Table.degreeZero x)
    (literalPrintedHullCoordinateWord_jet21 hb i Q)

theorem literalPrintedHullCoordinateClass_restrict21 (hb : Splits F b)
    (M : Hoch.Model (literalTargetCoordinateTable21 F))
    (H : Hoch.Model (literalPrintedCoordinateHull21 hb).dg)
    (q : Hoch.FullMap (literalPrintedHullCoordinateInclusion21 hb)
      (literalPrintedHullCoordinateInclusion_total21 hb) H M) (i : I) :
    q.run.run (-1) (M.cls (Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i))) =
      H.cls (literalPrintedHullCoordinateWord21 hb i) :=
  q.induces _

#print axioms literalPrintedHullCoordinateWord_act21
#print axioms literalPrintedHullCoordinateClass_restrict21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
