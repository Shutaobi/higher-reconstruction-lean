import HigherReconstruction.HHBarCharActualGeometricRhoAlphaHFin0

/-! The first native restriction of the very same original strict cycle.
We take the cohomology read for just one restriction at a time. -/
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

universe u v w

theorem actualGeomRhoSingleRestriction_cls {κ : Type u} [Field κ]
    {S : Type v} [CommRing S] {φ : κ →+* S}
    {B : DiagonalDGA.Algebra.{u,w} κ} {L : DiagonalDGA.Algebra.{v,w} S}
    (a : DiagonalDGA.Morphism φ B L) (P : ModuleR L.source) (m : ℤ)
    (z : cycles (maps P P) m) :
    onH (a.resMaps P P) m (reduceH φ (maps P P) m (cls (maps P P) m z)) =
      cls (maps (a.res P) (a.res P)) m
        (onCycles (a.resMaps P P) m (DiagonalDGA.reduceCycle (D := maps P P) φ z)) := by
  rw [reduceH_cls, onH_cls]

variable {k : Type} {n : ℕ} [Field k] [CharZero k]
  {b : Fin n → P k (Fin n)} {T : Finset (Fin n)} (ad : Adapted T b)
  {F : P k (Fin n)} (hb : Splits F b)

def actualGeomRhoAlphaStrictCycle_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    cycles (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m :=
  let L := actualOriginalCompletedProbe_fin0 hb
  onCycles ((dgAlpha hb).resMaps L L) m
    (DiagonalDGA.reduceCycle (D := maps L L) (constantMap k (Fin n))
      (onCycles (DiagonalComparison.strict (embed_split hb)) m x))

theorem actualGeomRhoAlphaStrictH_cls_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoAlphaStrictH_fin0 hb m x =
      cls (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m
        (actualGeomRhoAlphaStrictCycle_fin0 hb m x) := by
  unfold actualGeomRhoAlphaStrictH_fin0 actualGeomRhoStrictH_fin0
    actualGeomRhoAlphaStrictCycle_fin0
  rw [onH_cls (DiagonalComparison.strict (embed_split hb)) x]
  exact actualGeomRhoSingleRestriction_cls (dgAlpha hb)
    (actualOriginalCompletedProbe_fin0 hb) m (onCycles (DiagonalComparison.strict (embed_split hb)) m x)

theorem actualGeomRhoEnvelopeStrictCycle_same_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    onCycles ((envelopeInclusion (incl ad) (incl_inj ad)).resMaps
         (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m
      (DiagonalDGA.reduceCycle
        (D := maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb))
        (RingHom.id k) (actualGeomRhoAlphaStrictCycle_fin0 hb m x)) =
    actualAlgebraicGeometricRestrictedStrictCycle ad hb m x :=
  rfl

#print axioms actualGeomRhoSingleRestriction_cls
#print axioms actualGeomRhoAlphaStrictH_cls_fin0
#print axioms actualGeomRhoEnvelopeStrictCycle_same_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
