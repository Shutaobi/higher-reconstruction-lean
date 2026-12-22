import HigherReconstruction.HHBarCharHExtJet
import HigherReconstruction.HHBarCharResidualOdd
import HigherReconstruction.DiagonalPointSlice
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
open FormalCoordinateErasure FormalSeriesPartial DiagonalRegularCoefficients
open Axis.Hyper
namespace HExt

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I} {F : P k I} {n p q : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
variable {R : Type*} [CommRing R]

open Axis.Residual Axis.Residual.Small PointRecovery.Corner

theorem in_max {x : P k I} (hx : constantCoeff x = 0) :
    x ∈ IsLocalRing.maximalIdeal (P k I) := by
  change ¬IsUnit x
  rw [MvPowerSeries.isUnit_iff_constantCoeff,hx]
  exact not_isUnit_zero

theorem shrink_constant (S : Finset I) (f : P k I) (hf : constantCoeff f=0) :
    constantCoeff (shrinkP k S f) = 0 := by
  obtain ⟨a,h⟩ := exists_splitting f hf
  exact constant_zero (residual_split S h)

theorem deep_simple {o : Option I} [Fintype J] (y : J → I) {w : J → I}
    (s : Shape o (Set.range w) b) : Deep (Layout.simple b y w o) := by
  let S := axes y w o
  intro i
  obtain ⟨a,h⟩ := exists_splitting (b i.1) (s.clean _)
  have r := residual_split S h
  change shrinkP k S (b i.1) ∈ IsLocalRing.maximalIdeal (P k (Rest S)) ^ 2
  rw [← r,sq]
  refine Ideal.sum_mem _ (fun j _ => Ideal.mul_mem_mul (in_max (constantCoeff_X j)) ?_)
  have d := j.property
  change j.val ∉ axes y w o at d
  rw [mem_axes] at d
  have u : j.val ∉ Set.range w := by
    rintro ⟨m,e⟩;exact d (.inr (.inl ⟨m,e.symm⟩))
  have t : some j.val ≠ o := fun e => d (.inr (.inr e))
  exact in_max (shrink_constant S (a j.val)
    ((first_coeff h j.val).symm.trans (s.rest _ u t i.val)))

theorem Deep.zero : Deep (0 : I → P k I) := fun _ => Ideal.zero_mem _

theorem Deep.cubic (d : Deep b) (hb : Splits F b) :
    F ∈ IsLocalRing.maximalIdeal (P k I) ^ 3 := by
  rw [← hb,show (3:ℕ)=2+1 by rfl,pow_succ']
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (in_max (constantCoeff_X i)) (d i)

#print axioms deep_simple
#print axioms Deep.cubic
end HExt
end HigherReconstruction.Characteristic.K
