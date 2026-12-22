import HigherReconstruction.HHBarCharBiAlgebraicGradedLinear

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
open DiagonalBar (markedTest algebraicCoeval algebraicCoeval_add algebraicCoeval_smul)

universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
  {b : I → P k I} {T : Finset I} (ad : Adapted T b)
  {F : P k I} (hb : Splits F b)


abbrev algebraicCycleForm (p : ℤ) :
    (source ad).bar.cycles p →ₗ[k] forms k (g (k:=k) (T:=T)) p :=
  ((source ad).bar.cycles p).subtype.codRestrict _ (fun z => z.property.1)

def algebraicCycleLinear (p : ℤ) :
    (source ad).bar.cycles p →ₗ[k] (algebraicHomComplex ad hb).X (p+1) :=
  (algebraicCochainLinear ad hb p).comp (algebraicCycleForm ad p)

theorem algebraicCycleLinear_read {p : ℤ} (z : (source ad).bar.cycles p) :
    algebraicCycleLinear ad hb p z =
      algebraicMap ad hb (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val
        from z.property.1) := rfl

theorem algebraicCycleLinear_closed {p : ℤ} (z : (source ad).bar.cycles p) :
    (algebraicHomComplex ad hb).d (p+1) (algebraicCycleLinear ad hb p z) = 0 := by
  rw [algebraicCycleLinear_read,algebraicMap_cycle]
  exact ((toTarget ad (markedTest z)).asCycle hb (incl_inj ad)).property

def algebraicCycleMap (p : ℤ) :
    (source ad).bar.cycles p →ₗ[k] cycles (algebraicHomComplex ad hb) (p+1) :=
  (algebraicCycleLinear ad hb p).codRestrict _ (algebraicCycleLinear_closed ad hb)

theorem algebraicCycleMap_app {p : ℤ} (z : (source ad).bar.cycles p) :
    (algebraicCycleMap ad hb p z).val =
      algebraicMap ad hb (show HigherReconstruction.Characteristic.Form (g (k:=k) (T:=T)) p z.val
        from z.property.1) :=
  algebraicCycleLinear_read ad hb z

theorem algebraicCycleMap_old {p : ℤ} (z : (source ad).bar.cycles p) :
    algebraicCycleMap ad hb p z = (toTarget ad (markedTest z)).asCycle hb (incl_inj ad) := by
  apply Subtype.ext
  exact (algebraicCycleMap_app ad hb z).trans (algebraicMap_cycle ad hb z)

#print axioms algebraicCycleLinear_read
#print axioms algebraicCycleLinear_closed
#print axioms algebraicCycleMap_app
#print axioms algebraicCycleMap_old
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
