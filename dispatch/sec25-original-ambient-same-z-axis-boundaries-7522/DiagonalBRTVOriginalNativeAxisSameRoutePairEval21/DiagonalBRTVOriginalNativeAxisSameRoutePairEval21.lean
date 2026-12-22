import HigherReconstruction.DiagonalBRTVOriginalUniformPairAmbientRead21
import HigherReconstruction.DiagonalBRTVOriginalNativeAxisSameRoutePairCenterRead21

/-! Restrict precisely the native class β of the chosen target axis
along the same route G. One mixed cocycle supplies the full-source
overlap and the two scalar actions, including the literal full
twisted-end evaluation on colour true. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalClasses PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalBar.Crossing.Two (Cocycle)

universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalNativeAxis_sameRoutePairEval21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k)
    (W : Potential k T) (j : J) :
    let P := U₀.panels.large
    let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
    let x := (P.trace G).result.op.run (-1) β
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
        (C.rawOf U₀).keller.point.run.run (-1) x ∧
      (∀ i : Bool, (G.center (C'.acting (P₀:=C'.thick) j)).val
        ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i)) ∧
      (G.center (C'.acting (P₀:=C'.thick) j)).val
          ((C.supportedPair C.supported W).obj true) =
        onH (AdaptedPair.move C.hb (deform C.ad W.order W.weight) (-1) (-1)) 0
          (C.evalTwist W z) := by
  intro P β x
  obtain ⟨z,hz,hread⟩ := originalUniformPair_ambientRead21 C U₀ W x
  have hb (i : Bool) :
      (G.center (C'.acting (P₀:=C'.thick) j)).val ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) :=
    (originalNativeAxis_sameRoutePairCenterRead21 C C' hc qR G U₀ W j i).symm.trans
      (hread i)
  exact ⟨z,hz,hb,(hb true).trans (C.evaluateTrue C.supported W z)⟩

#print axioms originalNativeAxis_sameRoutePairEval21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
