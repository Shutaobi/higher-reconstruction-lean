import HigherReconstruction.DiagonalBRTVLiteralPrintedCoordinateHullCenter21

/-! Restrict the actual coefficient scalar word to the original literal
residue Hull via its literal full inclusion. The relation is on all
typed words, not only their evaluations on selected labels. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed PointRecovery.Morita
open Table.Walk (Cycle Total Fits)
universe u
variable {k I : Type u} [Field k] [Fintype I]
variable {F : P k I} {b : I → P k I}

def literalPrintedHullCoordinateInclusion21 (hb : Splits F b) :
    (literalPrintedCoordinateHull21 hb).dg.Embedding (literalTargetCoordinateTable21 F) where
  obj := Subtype.val
  arrow := Table.identity _

theorem literalPrintedHullCoordinateInclusion_total21 (hb : Splits F b) :
    Total (literalPrintedHullCoordinateInclusion21 hb) := by
  intro X Y n
  exact Function.bijective_id

def literalPrintedHullCoordinateWord21 (hb : Splits F b) (i : I) :
    Cycle (literalPrintedCoordinateHull21 hb).dg 0 :=
  Cycle.restrict (literalPrintedHullCoordinateInclusion_total21 hb)
    (Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i))

theorem literalPrintedHullCoordinateWord_terms21 (hb : Splits F b) (i : I) :
    Fits (literalPrintedHullCoordinateInclusion21 hb)
      (literalPrintedHullCoordinateWord21 hb i).terms
      (Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).terms :=
  Cycle.restrict_eq (literalPrintedHullCoordinateInclusion_total21 hb) _

theorem literalPrintedHullCoordinateWord_jet21 (hb : Splits F b) (i : I)
    (Q : (literalPrintedCoordinateHull21 hb).Obj) :
    (literalPrintedHullCoordinateWord21 hb i).jet.z Q =
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)).z Q.val) := by
  let s := Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
  let c := Z2.literalNativeScalarWords21 (algebraMap k (P k I)) F (MvPowerSeries.X i)
  apply Subtype.ext
  have h₀ : ((literalPrintedHullCoordinateWord21 hb i).jet.z Q).val =
      (c.jet.z Q.val).val :=
    (Cycle.restrict_output (literalPrintedHullCoordinateInclusion_total21 hb) c Q) [] PUnit.unit
  exact h₀.trans (congrArg (fun z : (literalTargetCoordinateTable21 F).ZMap Q.val Q.val 0 =>
    z.val) (congrFun (Cycle.central_head s) Q.val))

#print axioms literalPrintedHullCoordinateInclusion_total21
#print axioms literalPrintedHullCoordinateWord_terms21
#print axioms literalPrintedHullCoordinateWord_jet21
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
