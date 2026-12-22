import HigherReconstruction.DiagonalBRTVOriginalNativeAxisSameRoutePairEval21
import HigherReconstruction.DiagonalBRTVChartChosenUniformAxisTwist21
import HigherReconstruction.DiagonalJetFiber

/-! One twist from the original same-chart route works for every target
coordinate. The boundary is the actual matrix representative obtained
from the very same paired restriction cocycle of its chosen ambient
class. No replacement of the marked object or Hochschild class. -/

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

theorem originalNativeAxis_sameRoutePairBoundary21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k) :
    ∃ W : Potential k T, ∀ j : J,
      let P := U₀.panels.large
      let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
      let x := (P.trace G).result.op.run (-1) β
      ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
        C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
          (C.rawOf U₀).keller.point.run.run (-1) x ∧
        C.evalTwist W z = 0 ∧
        ∃ H : ordinary k I, wt (-1) H ∧
          (deform C.ad W.order W.weight).df (-1) (-1) H =
            realize k T ((source C.ad).bar.empty (-1) (z.atObj true)).val := by
  obtain ⟨W,hW⟩ := chosenUniformAxisTwist21 C C' U₀ G
  refine ⟨W,?_⟩
  intro j P β x
  obtain ⟨z,hz,_,he⟩ := originalNativeAxis_sameRoutePairEval21 C C' hc qR G U₀ W j
  let M := deform C.ad W.order W.weight
  let F := AdaptedPair.move C.hb M (-1) (-1)
  have hAction :
      (G.center (C'.acting (P₀:=C'.thick) j)).val
        ((C.supportedPair C.supported W).obj true) = 0 := hW j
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
  exact ⟨z,hz,hEval,a.val,a.property,congrArg Subtype.val ha⟩

#print axioms originalNativeAxis_sameRoutePairBoundary21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
