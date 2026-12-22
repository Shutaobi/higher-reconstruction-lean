import HigherReconstruction.DiagonalBRTVOriginalChartFixedTwistAxisFromSelectedNullAt21
import HigherReconstruction.DiagonalBRTVOriginalNativeAxisSameRoutePairEval21
import HigherReconstruction.DiagonalJetFiber

/-! Apply the exact native same-class pair read once at the fixed W
on the supplied route G. Its own true coefficient bounds, while the
given right probe V has the literal original scalar primitive. The
only existential choice here is the mixed cocycle and its primitives;
neither W nor V is chosen again. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalWeights
  DiagonalTower DiagonalEnriched DiagonalClasses PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalBar.Crossing.Two (Cocycle)

universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalNativeAxis_fixedTwistSameZBoundary21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k)
    (W : Potential k T) (V : C'.geometry.Obj)
    (hGV : G.carries (⟨C.twist W,C.twist_in_thick W⟩ : C.geometry.Obj) V)
    (hV : PointRecovery.NullAt V.val) (j : J) :
    let P := U₀.panels.large
    let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
    let x := (P.trace G).result.op.run (-1) β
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
      ∃ H₁ : (C'.geometry.dg.hom V V).X (-1),
        (C'.geometry.dg.hom V V).d (-1) H₁ =
          (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick
            (MvPowerSeries.X j) V).val := by
  intro P β x
  obtain ⟨hAction,hRight⟩ := originalChart_fixedTwistAxis_of_carriedNullAt21 C C' G W V hGV hV j
  obtain ⟨z,hz,hcolors,he⟩ := originalNativeAxis_sameRoutePairEval21 C C' hc qR G U₀ W j
  let M := deform C.ad W.order W.weight
  let F := AdaptedPair.move C.hb M (-1) (-1)
  have hPush : onH F 0 (C.evalTwist W z) = 0 := he.symm.trans hAction
  have hMapZero :
      onH F 0 (0 : DiagonalClasses.H (M.full (-1) (-1)) 0) = 0 :=
    (onH F 0).toAddMonoidHom.map_zero'
  have hEval : C.evalTwist W z = 0 :=
    (onH_bij F (AdaptedPair.move_cover C.hb M (-1) (-1)).quasi 0).1
      (hPush.trans hMapZero.symm)
  have hClass :
      DiagonalClasses.cls (M.full (-1) (-1)) ((-1 : ℤ) + 1)
        (Family.atMatrix M C.ad (-1) ((source C.ad).bar.empty (-1) (z.atObj true))) = 0 :=
    hEval
  obtain ⟨a,ha⟩ := zero_boundary (p := -1) hClass
  exact ⟨z,hz,hcolors,hEval,⟨a.val,a.property,congrArg Subtype.val ha⟩,hRight⟩

#print axioms originalNativeAxis_fixedTwistSameZBoundary21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
