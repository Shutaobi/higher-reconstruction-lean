import HigherReconstruction.HRMarkedOriginalKellerTwoGraph31

/-! The two chosen graph maps feed the original two-object color pair.
One actual cocycle simultaneously reads the reduced degree-zero class
and the actual evaluations at both original probes. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
open DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CorrectedCycleLifts CompletedMixedCoordinates CompletedDiagonalCliffordMap
open BarTriangular BarCoderivation BarVariation BarMarked BarDesuspension HHBarMap
open PointRecovery PointRecovery.Morita DiagonalPowerBoxes Hyper
open DiagonalBar.Paint
open DiagonalBar.Crossing.Two (Cocycle)
universe u v
variable {k : Type u} {I : Type v} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b : I → P k I} {T : Finset I} (C : Chart T b) (H : Hoch.Standard.{u,v} k)
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 6200

private abbrev originalCombinedGraphClass31 (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :=
    (C.auxiliary.inv C.auxiliary_bij).run (-1)
      ((C.rawOf H.uniform).ordinary.run.run (-1)
        ((C.originalWholeInGraphLeft31 H).run.run (-1)
          (((C.originalWholeInGraphRight31 H).run.inv
            (C.originalWholeInGraphRightBij31 H)).run (-1) x)))

theorem originalKellerPairAtZero_read31 (W : Potential k T)
    (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :
    ((C.rawOf H.uniform).keller.pair W).atZero.run (-1) x =
      originalCombinedGraphClass31 C H x := by
  let K := (C.rawOf H.uniform).keller
  have eq := K.compose W ⟨C.agreement W⟩ (C.color_full W) C.whole_full x
  exact eq.trans (C.originalKellerTwoGraph_read31 H x)

theorem originalKellerPair_bothActual31 (W : Potential k T)
    (x : (H.panels.large.atCat C.geometry).groups.X (-1)) :
    ∃ z : Cocycle (twistOdd C.ad W.order W.weight) (-1),
      (source C.ad).bar.cls (-1) (z.atObj false) = originalCombinedGraphClass31 C H x ∧
      ∀ i : Bool, (((C.rawOf H.uniform).keller.ambient).act x).val
          ((C.supportedPair C.supported W).obj i) =
        (C.supportedPair C.supported W).mapH i i (C.evaluateTwo W z i) := by
  obtain ⟨z,hz,e⟩ := ((C.rawOf H.uniform).keller.pair W).choose x
  exact ⟨z,hz.trans (C.originalKellerPairAtZero_read31 H W x),e⟩

#print axioms originalKellerPairAtZero_read31
#print axioms originalKellerPair_bothActual31
end HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet.Chart
