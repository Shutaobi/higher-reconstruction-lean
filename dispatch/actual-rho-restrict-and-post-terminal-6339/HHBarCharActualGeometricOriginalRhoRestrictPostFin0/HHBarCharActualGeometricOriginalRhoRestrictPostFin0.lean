import HigherReconstruction.HHBarCharActualGeometricRhoAlphaHFin0

/-! The second fixed restriction and the final same-rho comparison.
The first congruence is already a named, fully typed equality. -/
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

theorem actualGeomRhoEnvelopeH_read_fin0 (m : ℤ) (x : cycles (endComplex (embedPotential F)) m) :
    actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m (actualGeomRhoAlphaPostH_fin0 hb R U m x) =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := by
  have hRead := actualGeomEnvelopeDerived_post_H_fin0 ad hb
    (Z := U.J) (actualGeomRhoAlphaUnit_fin0 hb R U) V m (actualGeomRhoAlphaStrictH_fin0 hb m x)
  have hz := actualOriginalRestrictedStrict_cls_fin0 ad hb m x
  have hPost := congrArg (actualGeomRhoEnvelopePostHMap_fin0 ad hb R U V m) hz
  have h := hRead.trans hPost
  exact h

theorem actualGeometricOriginalRho_restrict_post_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalRhoDoubleDerivedClass_fin0 ad hb R U V m x =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := by
  have h := congrArg (actualGeomRhoEnvelopeHMap_fin0 ad hb R U V m)
    (actualGeomRhoAlphaH_read_fin0 hb R U m x)
  exact h.trans (actualGeomRhoEnvelopeH_read_fin0 ad hb R U V m x)

#print axioms actualGeomRhoEnvelopeH_read_fin0
#print axioms actualGeometricOriginalRho_restrict_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
