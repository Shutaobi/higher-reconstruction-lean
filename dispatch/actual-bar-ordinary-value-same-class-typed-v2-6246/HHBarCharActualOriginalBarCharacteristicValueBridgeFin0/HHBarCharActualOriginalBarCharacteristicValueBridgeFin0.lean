import HigherReconstruction.HHBarCharActualGeometricSectionStrictProjectedClassFin0
import HigherReconstruction.HHBarCharActualOriginalTargetUnbaseReadsFin0

/-! Once the two literal native classes agree, compare their ordinary
values by the verified fixed-unit, projection and scalar read maps. -/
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


private theorem compare_three_eval_reads {A B C D : Type*}
    (f : A → B) (g : B → C) (h : C → D)
    {u v : A} {a b : C} {c d : D} (e : u = v)
    (ha : g (f u) = a) (hb : g (f v) = b)
    (hc : h a = c) (hd : h b = d) : c = d := by
  rw [← hc, ← hd, ← ha, ← hb, e]

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

def actualOriginalBar_valueMatches_fin0 (p : ℤ) (z : (source ad).bar.cycles p)
    (x : cycles (endComplex (embedPotential F)) (p+1)) : Prop :=
  ∀ y : cycles ((probeH hb).c ()) 0, sendB hb 0 y = bUnit hb →
    cls (ordinaryK b) (p+1) (DiagonalOrdinary.value hb x y) =
      pointIso ad p ((source ad).bar.chi p ((source ad).bar.cls p z))

theorem actualOriginalBar_valueMatches_of_same_lift_cls_fin0 (p : ℤ)
    (z : (source ad).bar.cycles p) (w : cycles (actualAlgebraicGeometricHomComplex ad hb) (p+1))
    (c : (algebraicHomComplex ad hb).X p)
    (hc : (actualAlgebraicGeometricPost ad hb).app (p+1) w.val +
      (algebraicHomComplex ad hb).d p c = (algebraicCycleMap ad hb p z).val)
    (x : cycles (endComplex (embedPotential F)) (p+1))
    (hx : cls (actualAlgebraicGeometricHomComplex ad hb) (p+1)
        (actualAlgebraicGeometricSectionStrictCycle_fin0 ad hb (p+1) x) =
      cls (actualAlgebraicGeometricHomComplex ad hb) (p+1) w) :
    actualOriginalBar_valueMatches_fin0 ad hb p z x := by
  intro y hy
  exact compare_three_eval_reads
    (onH (actualAlgebraicGeometricFixedUnitEval ad hb) (p+1))
    (onH ((actualAlgebraicGeometricAug ad hb).atObj ()) (p+1))
    (actualAlgebraicOriginalTarget_unbaseH_fin0 ad hb (p+1))
    hx
    (actualAlgebraicGeometricSectionStrict_projClass_fin0 ad hb (p+1) x y hy)
    (actualAlgebraicGeometricCycle_fixedUnit_fin0 ad hb p z w c hc)
    (actualAlgebraicOriginalTarget_unbaseH_strictEval_fin0 ad hb (p+1) x y)
    (actualAlgebraicOriginalTarget_unbaseH_barEval_fin0 ad hb p z)

#print axioms actualOriginalBar_valueMatches_of_same_lift_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
