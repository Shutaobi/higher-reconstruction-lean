import HigherReconstruction.DiagonalBRTVOriginalNativeAxisFixedTwistSameZBoundary21
import HigherReconstruction.DiagonalBRTVOriginalChartSameRightTargetAxisFromNativeBoundary21

/-! The two exact reads at the very same old W,V,Z. Each given index
chooses one original paired class representative z; its signed
matrix boundary and the exact right coordinate reads are retained. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalWeights
  DiagonalTower PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open DiagonalBar.Crossing.Two (Cocycle)

universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

def OriginalSelectedProbeSameZAxis21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k)
    (W : Potential k T)
    (V : C'.geometry.Obj) (Z : (originalChartLiteralPointHull21 C').Obj) : Prop :=
  ∀ j : J,
    let panel := U₀.panels.large
    let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
    let x := (panel.trace G).result.op.run (-1) β
    let N : Hoch.Model (literalTargetCoordinateTable21 C'.F) := panel.atCat (ordinary C'.F).model
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
        (C.rawOf U₀).keller.point.run.run (-1) x ∧
      (∀ i : Bool, (G.center (C'.acting (P₀:=C'.thick) j)).val
        ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i)) ∧
      C.evalTwist W z = 0 ∧
      (∃ H : ordinary k I, wt (-1) H ∧
        (deform C.ad W.order W.weight).df (-1) (-1) H =
          realize k T ((source C.ad).bar.empty (-1) (z.atObj true)).val) ∧
      (∃ H₁ : (C'.geometry.dg.hom V V).X (-1),
        (C'.geometry.dg.hom V V).d (-1) H₁ =
          (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick
            (MvPowerSeries.X j) V).val) ∧
      (C'.acting (P₀:=C'.thick) j).val V = 0 ∧
      ((panel.atCat C'.geometry).reading.act β).val V = 0 ∧
      (literalPrintedCoordinateHullCenter21 N C'.hb j).val Z = 0 ∧
      (literalTargetCoordinateTable21 C'.F).DegreeMinusOneBoundary21 Z.val
        ((Z2.literalNativeStrictScalar21 (algebraMap k (P k J)) C'.F (MvPowerSeries.X j)).z Z.val).val

theorem originalSelectedProbe_sameZAxis21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k)
    (W : Potential k T)
    (V : C'.geometry.Obj) (Z : (originalChartLiteralPointHull21 C').Obj)
    (hGV : G.carries (⟨C.twist W,C.twist_in_thick W⟩ : C.geometry.Obj) V)
    (hE : (((originalChartLiteralHullEntryRoute21 C' hc).trans qR).trans qR.symm).carries V Z)
    (hV : PointRecovery.NullAt V.val) :
    OriginalSelectedProbeSameZAxis21 C C' hc qR G U₀ W V Z := by
  intro j panel β x N
  obtain ⟨z,hz,hcolors,hEval,hSource,hNative⟩ :=
    originalNativeAxis_fixedTwistSameZBoundary21 C C' hc qR G U₀ W V hGV hV j
  have hTarget := originalChart_sameRightTargetAxis_of_nativeBoundary21 C' hc qR U₀ V Z hE j hNative
  exact ⟨z,hz,hcolors,hEval,hSource,hNative,hTarget⟩

#print axioms OriginalSelectedProbeSameZAxis21
#print axioms originalSelectedProbe_sameZAxis21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
