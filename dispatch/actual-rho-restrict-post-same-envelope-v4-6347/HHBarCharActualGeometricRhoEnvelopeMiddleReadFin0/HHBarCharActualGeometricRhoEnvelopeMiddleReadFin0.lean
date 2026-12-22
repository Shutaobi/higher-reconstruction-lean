import HigherReconstruction.HHBarCharActualGeometricRhoAlphaHFin0

/-! The genuine envelope restriction on a neutral absolute-diagonal
class, and its actual marked strict-cycle read. -/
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

variable (R : Resolution (actualOriginalCompletedProbe_fin0 hb))
  (U : Resolution ((dgAlpha hb).res R.J))

variable (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res U.J))

def actualGeomRhoEnvelopeHMap_fin0 (m : ℤ) :
    H (maps (actualOriginalAbsoluteProbe_fin0 hb) U.J) m →
      H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  let A := actualOriginalAbsoluteProbe_fin0 hb
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  fun v => onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m v)

def actualGeomRhoEnvelopePostHMap_fin0 (m : ℤ) :
    H (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m →
      H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  let f := (a.resolved ((dgAlpha hb).resolved R U) V).unit
  fun v => onH (postLinear (actualAlgebraicGeometricRestrictedProbe ad hb) f) m v

def actualOriginalRhoDoubleDerivedClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m
    (actualGeomRhoAlphaHMap_fin0 hb R U m (actualGeomRhoSourceH_fin0 hb R m x))

def actualOriginalRhoRestrictedPostClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m
    (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))

def actualGeomRhoEnvelopeRestrictHMap_fin0 (m : ℤ) :
    H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m →
      H (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
        (actualAlgebraicGeometricRestrictedProbe ad hb)) m :=
  let A := actualOriginalAbsoluteProbe_fin0 hb
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  fun z => onH (a.resMaps A A) m (reduceH (RingHom.id k) (maps A A) m z)

theorem actualGeomRhoEnvelopeHMap_post_fin0 (m : ℤ)
    (z : H (maps (actualOriginalAbsoluteProbe_fin0 hb) (actualOriginalAbsoluteProbe_fin0 hb)) m) :
    actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m
      (onH (postLinear (actualOriginalAbsoluteProbe_fin0 hb)
        (actualGeomRhoAlphaUnit_fin0 hb R U)) m z) =
    actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m
      (actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m z) := by
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  have hf : (a.resolved ((dgAlpha hb).resolved R U) V).unit =
      V.unit.comp (a.resNat (actualGeomRhoAlphaUnit_fin0 hb R U)) := rfl
  unfold actualGeomRhoEnvelopeHMap_fin0 actualGeomRhoEnvelopePostHMap_fin0
    actualGeomRhoEnvelopeRestrictHMap_fin0
  rw [hf]
  exact actualGeomEnvelopeDerived_post_H_fin0 ad hb
    (Z := U.J) (actualGeomRhoAlphaUnit_fin0 hb R U) V m z

theorem actualGeomRhoEnvelopeStrict_cls_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeRestrictHMap_fin0 ad hb m (actualGeomRhoAlphaStrictH_fin0 hb m x) =
    cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
      (actualAlgebraicGeometricRestrictedProbe ad hb)) m
        (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) := by
  unfold actualGeomRhoEnvelopeRestrictHMap_fin0 actualGeomRhoAlphaStrictH_fin0
    actualGeomRhoStrictH_fin0 actualOriginalAbsoluteProbe_fin0 actualOriginalCompletedProbe_fin0
  exact actualOriginalRestrictedStrict_cls_fin0 ad hb m x

#print axioms actualGeomRhoEnvelopeHMap_post_fin0
#print axioms actualGeomRhoEnvelopeStrict_cls_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
