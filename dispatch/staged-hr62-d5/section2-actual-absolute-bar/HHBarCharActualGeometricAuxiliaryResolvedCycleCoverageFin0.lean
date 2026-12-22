import HigherReconstruction.HHBarCharActualGeometricAuxiliaryCycleChainFin0
import HigherReconstruction.HHBarCharActualGeometricAuxiliaryChainQuasisFin0
import HigherReconstruction.HHBarCharActualAuxiliaryReducedClassTransport

/-! Coverage of the actual resolved mapping classes by the specified
three native cochain legs and the genuine section. The auxiliary target
will be cancelled before comparing the original geometric classes. -/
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

theorem actualGeometricAuxBeforeCycle_cover_fin0 (h : Nonlinear (embedPotential F))
    (m : ℤ) (v : DiagonalClasses.H (maps (actualAlgebraicGeometricBar ad)
      (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m) :
    ∃ x : cycles (endComplex (embedPotential F)) m,
      onH (before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift
        (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m
        (cls (maps (actualAlgebraicGeometricRestrictedProbe ad hb)
          (actualGeometricAuxResolvedProbe_fin0 ad hb h).J) m
            (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x)) = v := by
  let L := DiagonalComparison.evaluated (embed_split hb)
  let A := (dgAlpha hb).res L
  let J := actualAlgebraicGeometricRestrictedProbe ad hb
  let R := actualGeometricAuxCompleted_fin0 hb h
  let U := actualGeometricAuxAbsolute_fin0 hb h
  let V := actualGeometricAuxEnvelope_fin0 ad hb h
  let S := (actualGeometricAuxResolvedProbe_fin0 ad hb h).J
  let fR := DiagonalComparison.rho (embed_split hb) R
  let fU := (dgAlpha hb).derived L U
  let fV := (envelopeInclusion (incl ad) (incl_inj ad)).derived A V
  let fS := before (actualAlgebraicGeometricSectionSolution_fin0 ad hb).lift S
  obtain ⟨v₂,h₂⟩ := (onH_bij fS (actualGeometricAuxBeforeSection_quasi_fin0 ad hb h) m).2 v
  obtain ⟨v₁,h₁⟩ := reducedClassTransport_surjective (RingHom.id k) fV m
    (actualGeometricAuxEnvelope_quasi_fin0 ad hb h) v₂
  obtain ⟨v₀,h₀⟩ := reducedClassTransport_surjective (constantMap k (Fin n)) fU m
    (actualGeometricAuxAbsolute_quasi_fin0 hb h) v₁
  obtain ⟨c,hR⟩ := (onH_bij fR (actualGeometricAuxCompleted_quasi_fin0 hb h) m).2 v₀
  obtain ⟨x,rfl⟩ := (exacts (endComplex (embedPotential F)) m).mkQ_surjective c
  have e₀ : cls (maps L R.J) m (actualGeometricAuxCompletedCycle_fin0 hb h m x) = v₀ := hR
  have e₁ : cls (maps A U.J) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x) = v₁ := by
    calc
      _ = reducedClassTransport (constantMap k (Fin n)) fU m
          (cls (maps L R.J) m (actualGeometricAuxCompletedCycle_fin0 hb h m x)) :=
        (reducedClassTransport_cls (constantMap k (Fin n)) fU m
          (actualGeometricAuxCompletedCycle_fin0 hb h m x)).symm
      _ = v₁ := by rw [e₀]; exact h₀
  have e₂ : cls (maps J S) m (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x) = v₂ := by
    calc
      _ = reducedClassTransport (RingHom.id k) fV m
          (cls (maps A U.J) m (actualGeometricAuxAbsoluteCycle_fin0 hb h m x)) :=
        (reducedClassTransport_cls (RingHom.id k) fV m
          (actualGeometricAuxAbsoluteCycle_fin0 hb h m x)).symm
      _ = v₂ := by rw [e₁]; exact h₁
  refine ⟨x, ?_⟩
  change onH fS m (cls (maps J S) m (actualGeometricAuxEnvelopeCycle_fin0 ad hb h m x)) = v
  rw [e₂]
  exact h₂

#print axioms actualGeometricAuxBeforeCycle_cover_fin0
end HigherReconstruction.Characteristic.K.Axis.MatrixBar
