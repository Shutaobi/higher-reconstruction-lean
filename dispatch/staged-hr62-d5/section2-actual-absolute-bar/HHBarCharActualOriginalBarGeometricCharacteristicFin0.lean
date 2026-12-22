import HigherReconstruction.HHBarCharActualGeometricStrictRepresentativeFin0
import HigherReconstruction.HHBarCharActualGeometricSectionStrictProjectedClassFin0
import HigherReconstruction.HHBarCharActualOriginalTargetUnbaseReadsFin0

/-! In the same Fin0 setting, the native original bar representative is
read by the frozen geometric characteristic calculation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.Axis.MatrixBar

open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open DiagonalEnriched DiagonalOrdinary.Biaction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open DiagonalRegularCoefficients FormalCoordinateErasure FormalSeriesPartial
open BarTriangular BarCoderivation BarDesuspension HHBarMap

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

theorem actualOriginalBar_geometric_characteristic_of_lift_fin0
    (h : Nonlinear (embedPotential F)) (p : ℤ) (z : (source ad).bar.cycles p)
    (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (hc : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val) :
    ∃ x : cycles (endComplex (embedPotential F)) (p+1),
      cls (actualAlgebraicGeometricHomComplex ad hb) (p+1)
        (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb (p+1) x) =
      cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w ∧
      ∀ y : cycles ((probeH hb).c ()) 0, sendB hb 0 y = bUnit hb →
        cls (ordinaryK b) (p+1) (DiagonalOrdinary.value hb x y) =
          pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) := by
  obtain ⟨x,hx⟩ := actualAlgebraicGeometricSectionStrict_represents_fin0 ad hb h (p+1) w
  refine ⟨x, hx, ?_⟩
  intro y hy
  let B := (algebraicBarTarget ad hb).c ()
  let V := actualAlgebraicGeometricRestrictedOriginalValue ad hb (p+1) x y
  let v := onH (actualAlgebraicBarFixedUnitEval ad hb) (p+1)
    (cls (algebraicHomComplex ad hb) (p+1) (algebraicCycleMap ad hb p z))
  have htest :
      actualAlgebraicGeometricSectionStrictEval_fin0 ad hb (p+1) x =
      onH (actualAlgebraicGeometricFixedUnitEval ad hb) (p+1)
        (cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w) :=
    congrArg (onH (actualAlgebraicGeometricFixedUnitEval ad hb) (p+1)) hx
  have hv : cls B (p+1) V = v :=
    (actualAlgebraicGeometricSectionStrict_projClass_fin0 ad hb (p+1) x y hy).symm.trans
      ((congrArg (onH ((actualAlgebraicGeometricAug ad hb).atObj ()) (p+1)) htest).trans
        (actualAlgebraicGeometricCycle_fixedUnit_fin0 ad hb p z w c hc))
  calc
    _ = actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1) (cls B (p+1) V) :=
      (actualAlgebraicOriginalTarget_unbaseH_strictEval_fin0 ad hb (p+1) x y).symm
    _ = actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1) v :=
      congrArg (actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1)) hv
    _ = _ := actualAlgebraicOriginalTarget_unbaseH_barEval_fin0 ad hb p z

theorem actualOriginalBar_geometric_characteristic_fin0 (h : Nonlinear (embedPotential F))
    (p : ℤ) (z : (source ad).bar.cycles p) :
    ∃ x : cycles (endComplex (embedPotential F)) (p+1),
      ∀ y : cycles ((probeH hb).c ()) 0, sendB hb 0 y = bUnit hb →
        cls (ordinaryK b) (p+1) (DiagonalOrdinary.value hb x y) =
          pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z)) := by
  obtain ⟨w,c,hc⟩ := actualAlgebraicGeometricCycle_lift_fin0 ad hb p z
  obtain ⟨x,_,hx⟩ := actualOriginalBar_geometric_characteristic_of_lift_fin0 ad hb h p z w c hc
  exact ⟨x,hx⟩

#print axioms actualOriginalBar_geometric_characteristic_of_lift_fin0
#print axioms actualOriginalBar_geometric_characteristic_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
