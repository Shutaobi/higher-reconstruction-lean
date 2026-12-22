import HigherReconstruction.DiagonalBRTVActualLiteralHullAxisBetaPointRestriction21
import HigherReconstruction.DiagonalEnhancementKeller
import HigherReconstruction.DiagonalWalkTheory

/-! Use the actual native axis class on the supplied same qR and G.
Read its contravariant action at both literal colours of the supplied
W; the cocycle witness in the two-colour restriction is not reselected. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open FormalDiagonalHessian DiagonalMixed DiagonalOrdinary PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalNativeAxis_sameRoutePairCenterRead21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k)
    (W : Potential k T) (j : J) :
    let P := U₀.panels.large
    let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
    let x := (P.trace G).result.op.run (-1) β
    ∀ i : Bool,
      ((P.atCat C.geometry).reading.act x).val ((C.supportedPair C.supported W).obj i) =
        (G.center (C'.acting (P₀:=C'.thick) j)).val ((C.supportedPair C.supported W).obj i) := by
  let P := U₀.panels.large
  let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
  have hb : (P.atCat C'.geometry).reading.act β = C'.acting (P₀:=C'.thick) j :=
    (originalChartLiteralHullAxisBeta_pointRestriction21 C' hc qR U₀ j).2.2
  have h := (P.action G β).trans (congrArg G.center hb)
  intro i
  exact congrArg (fun c : C.geometry.dg.Center => c.val ((C.supportedPair C.supported W).obj i)) h

#print axioms originalNativeAxis_sameRoutePairCenterRead21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
end
