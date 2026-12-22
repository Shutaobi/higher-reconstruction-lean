import HigherReconstruction.HHBarCharImage
import HigherReconstruction.DiagonalLemma22

/-!
Canonical K-injective replacements of the actual diagonal. There are
no choices of resolutions, realization, comparison or transfer maps in
the hypotheses. The claim here is restricted to the ambient dg algebra.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
variable {T : Finset I} (hb : Splits F b)
  (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2)

abbrev canonical :=
  hochschildResolution hb (completedResolution hb (nonlinear_origin h))
    (restrictedResolution hb (nonlinear_origin h))

theorem image_diagonal (hm : Flow.Maximal T F) (ha : Adapted T b) (x : cycles (ordinaryK b) n) :
    (∃ u, characteristic hb (canonical hb h) n u = cls (ordinaryK b) n x) ↔
      small k I x.val.val ∈ central k T :=
  image hb _ _ (lemma22_of_split hb h) hm ⟨ha,minimal_split hb (nonlinear_origin h)⟩ x

#print axioms image_diagonal
end HigherReconstruction.Characteristic.K
