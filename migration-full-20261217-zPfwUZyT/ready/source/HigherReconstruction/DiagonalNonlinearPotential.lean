import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
import HigherReconstruction.DiagonalAbsoluteConstructed

/-! # From the manuscript hypothesis F ∈ m² to the concrete splitting and nonlinear conditions -/
namespace HigherReconstruction.DiagonalOrdinary
noncomputable section
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar
open scoped Classical
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I]
open DiagonalTower DiagonalRight DiagonalPhi
open DiagonalTensor
open DiagonalDGA DiagonalEnriched DiagonalComparison DiagonalClasses DiagonalEnd DiagonalResidue
variable [CharZero k] {F : P k I} {b : I → P k I} (hb : Splits F b)
open DiagonalForms



open FormalSeriesPartial

omit [CharZero k] [Fintype I] in
theorem maximal_zero (h : F ∈ IsLocalRing.maximalIdeal (P k I)) :
    constantCoeff F = 0 := by
  change ¬IsUnit F at h
  rw [MvPowerSeries.isUnit_iff_constantCoeff,isUnit_iff_ne_zero,not_not] at h
  exact h

omit [CharZero k] [Fintype I] in
theorem vanishes_linear (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) (i : I) :
    coeff (bump i) F = 0 := by
  rw [sq] at h
  refine Submodule.mul_induction_on (C:=fun x => coeff (bump i) x = 0) h ?_ ?_
  · intro x hx y hy
    rw [← derivative_at_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      map_add,map_mul,map_mul,maximal_zero hx,maximal_zero hy,zero_mul,zero_mul,zero_add]
  · intro x y hx hy
    rw [map_add,hx,hy,zero_add]

omit [CharZero k] [Fintype I] in
theorem nonlinear_origin (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) :
    Nonlinear (embedPotential F) := by
  constructor
  · exact embed_zero (maximal_zero (Ideal.pow_le_self (by decide : 2≠0) h))
  · intro i
    rw [embedPotential,coeff_map,vanishes_linear h,map_zero]

omit [CharZero k] in
theorem has_splitting (h : F ∈ IsLocalRing.maximalIdeal (P k I) ^ 2) : ∃ b, Splits F b :=
  exists_splitting F (maximal_zero (Ideal.pow_le_self (by decide : 2≠0) h))

#print axioms nonlinear_origin
#print axioms has_splitting
end
end HigherReconstruction.DiagonalOrdinary
