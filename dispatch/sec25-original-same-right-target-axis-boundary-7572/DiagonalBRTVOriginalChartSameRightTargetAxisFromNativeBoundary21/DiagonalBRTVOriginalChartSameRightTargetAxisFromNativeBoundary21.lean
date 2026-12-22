import HigherReconstruction.DiagonalBRTVActualLiteralHullAxisBetaPointRestriction21
import HigherReconstruction.DiagonalBRTVOriginalChartLiteralHullEntryCenter21

/-! Read the given literal native degree-minus-one boundary at the
already selected probe V. Compare this class with the original beta
and with the printed coordinate on the already selected right Z
through exactly the given same-right carry. No transport of a chosen
primitive through a reversed arrow is asserted. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre

universe u
variable {k I : Type u} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable {b : I → P k I} {T : Finset I}

theorem originalChart_sameRightTargetAxis_of_nativeBoundary21 (C : Chart T b)
    (hc : Table.Karoubi.closed (free C.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C) S)
    (U₀ : Hoch.Uniform.{u,u} k)
    (V : C.geometry.Obj) (Z : (originalChartLiteralPointHull21 C).Obj)
    (hE : (((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm).carries V Z)
    (i : I)
    (hV : ∃ a : (C.geometry.dg.hom V V).X (-1),
      (C.geometry.dg.hom V V).d (-1) a =
        (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k I)) C.thick
          (MvPowerSeries.X i) V).val) :
    let N : Hoch.Model (literalTargetCoordinateTable21 C.F) :=
      U₀.panels.large.atCat (ordinary C.F).model
    let β := originalChartLiteralHullAxisBeta21 C hc qR U₀ i
    (C.acting (P₀:=C.thick) i).val V = 0 ∧
    ((U₀.panels.large.atCat C.geometry).reading.act β).val V = 0 ∧
    (literalPrintedCoordinateHullCenter21 N C.hb i).val Z = 0 ∧
    (literalTargetCoordinateTable21 C.F).DegreeMinusOneBoundary21 Z.val
      ((Z2.literalNativeStrictScalar21 (algebraMap k (P k I)) C.F (MvPowerSeries.X i)).z Z.val).val := by
  intro N β
  let z : C.geometry.dg.ZMap V V 0 :=
    scalarCycle (algebraMap k (DiagonalPowerBoxes.R k I)) C.thick (MvPowerSeries.X i) V
  have hChart : (C.acting (P₀:=C.thick) i).val V = 0 := by
    change Table.degreeZero z = 0
    exact (Table.degreeZero_iff_degreeMinusOneBoundary21 C.geometry.dg V z).mpr hV
  have hBeta : (U₀.panels.large.atCat C.geometry).reading.act β = C.acting (P₀:=C.thick) i :=
    (originalChartLiteralHullAxisBeta_pointRestriction21 C hc qR U₀ i).2.2
  have hBetaV : ((U₀.panels.large.atCat C.geometry).reading.act β).val V = 0 :=
    (congrArg (fun a : C.geometry.dg.Center => a.val V) hBeta).trans hChart
  let E := ((originalChartLiteralHullEntryRoute21 C hc).trans qR).trans qR.symm
  let c := literalPrintedCoordinateHullCenter21 N C.hb i
  have hC : E.center c = C.acting (P₀:=C.thick) i :=
    originalChartLiteralHullEntry_sameRightCoordinateCenter21 C hc qR N i
  have hEzero : (E.center c).val V = 0 :=
    (congrArg (fun a : C.geometry.dg.Center => a.val V) hC).trans hChart
  have hZ : c.val Z = 0 := (E.center_zero c hE).mp hEzero
  have hLiteral : (literalTargetCoordinateCenter21 N i).val Z.val = 0 :=
    (literalPrintedCoordinateHullCenter_read21 N C.hb i Z).symm.trans hZ
  exact ⟨hChart,hBetaV,hZ,(literalTargetCoordinateCenter_zero_iff21 N i Z.val).mp hLiteral⟩

#print axioms originalChart_sameRightTargetAxis_of_nativeBoundary21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
