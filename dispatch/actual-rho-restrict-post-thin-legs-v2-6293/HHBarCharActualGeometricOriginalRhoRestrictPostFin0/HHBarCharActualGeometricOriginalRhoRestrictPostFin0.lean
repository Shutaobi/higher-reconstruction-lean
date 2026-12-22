import HigherReconstruction.HHBarCharActualGeometricDerivedPostLegsFin0

/-! Compose the two separately typed original restriction legs. The
resolved post route still acts on the same restricted strict operator. -/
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
  (V : Resolution ((envelopeInclusion (incl ad) (incl_inj ad)).res U.J))

def actualOriginalRhoDoubleDerivedClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  let L := actualOriginalCompletedProbe_fin0 hb
  let A := actualOriginalAbsoluteProbe_fin0 hb
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  let u := onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x)
  let v := onH ((dgAlpha hb).derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m u)
  onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m v)

def actualOriginalRhoRestrictedPostClass_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    H (maps (actualAlgebraicGeometricRestrictedProbe ad hb) V.J) m :=
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let f := (a.resolved ((dgAlpha hb).resolved R U) V).unit
  onH (postLinear J f) m
    (cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x))

theorem actualGeometricOriginalRho_restrict_post_fin0 (m : ℤ)
    (x : cycles (endComplex (embedPotential F)) m) :
    actualOriginalRhoDoubleDerivedClass_fin0 ad hb R U V m x =
      actualOriginalRhoRestrictedPostClass_fin0 ad hb R U V m x := by
  let L := actualOriginalCompletedProbe_fin0 hb
  let α := dgAlpha hb
  let A := actualOriginalAbsoluteProbe_fin0 hb
  let a := envelopeInclusion (incl ad) (incl_inj ad)
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let j := U.unit.comp (α.resNat R.unit)
  let f := V.unit.comp (a.resNat j)
  let z := onH (DiagonalComparison.strict (embed_split hb)) m (cls (endComplex (embedPotential F)) m x)
  let z₁ := onH (α.resMaps L L) m (reduceH (constantMap k (Fin n)) (maps L L) m z)
  let z₂ := onH (a.resMaps A A) m (reduceH (RingHom.id k) (maps A A) m z₁)
  have hR := actualOriginalRho_post_cls_fin0 hb R m x
  have h₁ : onH (α.derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m
        (onH (DiagonalComparison.rho (embed_split hb) R) m (cls (endComplex (embedPotential F)) m x))) =
      onH (postLinear A j) m z₁ := by
    calc
      _ = onH (α.derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m
          (onH (postLinear L R.unit) m z)) :=
        congrArg (fun v : H (maps L R.J) m =>
          onH (α.derived L U) m (reduceH (constantMap k (Fin n)) (maps L R.J) m v)) hR
      _ = _ := actualGeomAbsoluteDerived_post_H_fin0 hb R U m z
  have h₂ : z₂ = cls (maps J J) m (actualAlgebraicGeometricRestrictedStrictCycle ad hb m x) :=
    actualOriginalRestrictedStrict_cls_fin0 ad hb m x
  calc
    _ = onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m
          (onH (postLinear A j) m z₁)) :=
      congrArg (fun v : H (maps A U.J) m =>
        onH (a.derived A V) m (reduceH (RingHom.id k) (maps A U.J) m v)) h₁
    _ = onH (postLinear J f) m z₂ := actualGeomEnvelopeDerived_post_H_fin0 ad hb j V m z₁
    _ = _ := congrArg (onH (postLinear J f) m) h₂

#print axioms actualGeometricOriginalRho_restrict_post_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
