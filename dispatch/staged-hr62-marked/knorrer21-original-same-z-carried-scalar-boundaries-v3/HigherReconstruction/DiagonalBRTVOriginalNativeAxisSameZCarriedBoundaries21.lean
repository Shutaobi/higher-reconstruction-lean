import HigherReconstruction.DiagonalBRTVOriginalNativeAxisSameRoutePairBoundary21
import HigherReconstruction.DiagonalTargetScalar

/-! Keep the actual mixed cocycle whose arity-zero matrix coefficient
bounds. Its original primitive maps to the literal native source End.
On any already named carried object the exact target coordinate scalar
bounds as well. This uses the original graded center along the same
route, not a chain-level transport of the chosen primitive along a
zigzag with reversed arrows. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart

open MvPowerSeries FormalDiagonalHessian DiagonalMixed DiagonalOrdinary DiagonalWeights
  DiagonalTower DiagonalEnriched DiagonalClasses PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalBar.Crossing.Two (Cocycle)

universe u
variable {k I J : Type u} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {b : I → P k I} {T : Finset I} {b' : J → P k J} {U : Finset J}

theorem originalNativeAxis_sameZCarriedBoundaries21 (C : Chart T b) (C' : Chart U b')
    (hc : Table.Karoubi.closed (free C'.F).dg)
    {S : Category.{u,u,u+1} k} (qR : Route (originalChartLiteralPointHull21 C') S)
    (G : Route C.geometry C'.geometry) (U₀ : Hoch.Uniform.{u,u} k) :
    ∃ W : Potential k T, ∀ (V : C'.geometry.Obj),
      G.carries ((C.supportedPair C.supported W).obj true) V →
      ∀ j : J,
        let P := U₀.panels.large
        let β := originalChartLiteralHullAxisBeta21 C' hc qR U₀ j
        let x := (P.trace G).result.op.run (-1) β
        let XW := (C.supportedPair C.supported W).obj true
        let M := deform C.ad W.order W.weight
        let F := AdaptedPair.move C.hb M (-1) (-1)
        ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
          C.auxiliary.run (-1) ((source C.ad).bar.cls (-1) (z.atObj false)) =
            (C.rawOf U₀).keller.point.run.run (-1) x ∧
          (G.center (C'.acting (P₀:=C'.thick) j)).val XW =
            onH F 0 (C.evalTwist W z) ∧
          (∃ H₀ : (C.geometry.dg.hom XW XW).X (-1),
            (C.geometry.dg.hom XW XW).d (-1) H₀ =
              (onCycles F 0 (Family.atMatrix M C.ad (-1)
                ((source C.ad).bar.empty (-1) (z.atObj true)))).val) ∧
          ∃ H₁ : (C'.geometry.dg.hom V V).X (-1),
            (C'.geometry.dg.hom V V).d (-1) H₁ =
              (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick (MvPowerSeries.X j) V).val := by
  obtain ⟨W,hW⟩ := originalNativeAxis_sameRoutePairBoundary21 C C' hc qR G U₀
  refine ⟨W,?_⟩
  intro V hV j P β x XW M F
  obtain ⟨z,hz,hEval,H,hH,hD⟩ := hW j
  obtain ⟨z',hz',_,he⟩ := originalNativeAxis_sameRoutePairEval21 C C' hc qR G U₀ W j
  have hc₀ : (source C.ad).bar.cls (-1) (z'.atObj false) =
      (source C.ad).bar.cls (-1) (z.atObj false) :=
    (C.auxiliary_bij (-1)).injective (hz'.trans hz.symm)
  have hc₁ : C.evalTwist W z' = C.evalTwist W z := by
    rw [C.specialized_eval W z', C.specialized_eval W z, hc₀]
  have hRead : (G.center (C'.acting (P₀:=C'.thick) j)).val XW =
      onH F 0 (C.evalTwist W z) :=
    he.trans (congrArg (fun t => onH F 0 t) hc₁)
  let a : (M.full (-1) (-1)).X (-1) := ⟨H,hH⟩
  let y := (source C.ad).bar.empty (-1) (z.atObj true)
  let c := Family.atMatrix M C.ad (-1) y
  have hMat : (M.full (-1) (-1)).d (-1) a = c.val := by
    apply Subtype.ext
    change M.df (-1) (-1) H = c.val.val
    exact hD.trans (Family.atMatrix_value M C.ad (-1) y).symm
  have hNative : (C.geometry.dg.hom XW XW).d (-1) (F.app (-1) a) =
      (onCycles F 0 c).val := by
    change _ = F.app 0 c.val
    calc
      _ = F.app 0 ((M.full (-1) (-1)).d (-1) a) := F.comm (-1) a
      _ = _ := congrArg (F.app 0) hMat
  have hMapZero :
      onH F 0 (0 : DiagonalClasses.H (M.full (-1) (-1)) 0) = 0 :=
    (onH F 0).toAddMonoidHom.map_zero'
  have hAct : (G.center (C'.acting (P₀:=C'.thick) j)).val XW = 0 :=
    hRead.trans ((congrArg (fun t => onH F 0 t) hEval).trans hMapZero)
  have hT := (G.center_zero (C'.acting (P₀:=C'.thick) j) hV).mp hAct
  exact ⟨z,hz,hRead,⟨F.app (-1) a,hNative⟩,
    PointRecovery.class_at_zero
      (scalarCycle (algebraMap k (DiagonalPowerBoxes.R k J)) C'.thick (MvPowerSeries.X j) V) hT⟩

#print axioms originalNativeAxis_sameZCarriedBoundaries21
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
