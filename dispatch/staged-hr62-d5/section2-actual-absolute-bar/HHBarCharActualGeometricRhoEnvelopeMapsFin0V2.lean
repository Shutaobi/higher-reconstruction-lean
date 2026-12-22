import HigherReconstruction.HHBarCharActualGeometricRhoAlphaHFin0

/-! Native H-maps for the same second restriction. The displayed
post-unit is the literal composition from the verified post-square. -/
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

universe u w

/-- The pure H-restriction interface at fixed scalar ring. Elaborate its
two stages with neutral algebra and module parameters. -/
private abbrev actualGeomSameScalarRestrictEndH {κ : Type u} [Field κ]
    {A L : DiagonalDGA.Algebra.{u,w} κ}
    (a : DiagonalDGA.Morphism (RingHom.id κ) A L)
    (P : ModuleR L.source) (m : ℤ) :
    H (maps P P) m → H (maps (a.res P) (a.res P)) m :=
  fun z => onH (a.resMaps P P) m (reduceH (RingHom.id κ) (maps P P) m z)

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
  let f := V.unit.comp (a.resNat (actualGeomRhoAlphaUnit_fin0 hb R U))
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
  actualGeomSameScalarRestrictEndH (envelopeInclusion (incl ad) (incl_inj ad))
    (actualOriginalAbsoluteProbe_fin0 hb) m

theorem actualGeomRhoEnvelopeUnit_resolved_fin0 :
    V.unit.comp ((envelopeInclusion (incl ad) (incl_inj ad)).resNat
      (actualGeomRhoAlphaUnit_fin0 hb R U)) =
    ((envelopeInclusion (incl ad) (incl_inj ad)).resolved ((dgAlpha hb).resolved R U) V).unit :=
  rfl

#print axioms actualGeomRhoEnvelopeUnit_resolved_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
