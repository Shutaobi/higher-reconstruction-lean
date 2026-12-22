import HigherReconstruction.DiagonalPositiveNilpotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-! # Locality of H⁰(Koszul) and the exact quotient by its positive ideal -/
namespace HigherReconstruction.DiagonalZero
noncomputable section
open CompletedDiagonalOperators CompletedDiagonalCliffordMap CompletedDiagonalFormal
open CompletedDiagonalSpecialization CompletedDiagonalSymbol CompletedMixedReduction
open CompletedMixedCoordinates CorrectedCycleLifts CorrectedLiftProduct
open FormalDiagonalHessian FormalSeriesPartial KoszulHessian SpecializedDiagonalWeights
open DiagonalWeights DiagonalEnd
universe u v
variable {k : Type u} {I : Type v} [Field k] [Fintype I] [DecidableEq I]
open DiagonalWick DiagonalWord DiagonalTower DiagonalForms KoszulExteriorCone DiagonalExterior
variable (F : P k I)
open DiagonalClasses DiagonalComparison DiagonalEnriched
variable [CharZero k]

open DiagonalResidue

def tjurina : (A F ⧸ positive F) ≃+* T F :=
  RingHom.quotientKerEquivOfSurjective (quotient_onto F)

theorem tjurina_apply (a : A F) :
    tjurina F (Ideal.Quotient.mk (positive F) a) = quotient F a := rfl

theorem unit_of_quotient (a : A F) (h : IsUnit (quotient F a)) : IsUnit a := by
  let b := split F (quotient F a)
  have hb : IsUnit b := h.map (split F)
  have hk : a-b ∈ positive F := by
    change quotient F (a-b) = 0
    rw [map_sub,show quotient F b = _ from split_right F (quotient F a),sub_self]
  have hn : IsNilpotent (a-b) := by
    obtain ⟨r,hr⟩ := positive_nilpotent F
    have hp := Ideal.pow_mem_pow hk r
    rw [hr] at hp
    exact ⟨r,hp⟩
  have e := hn.isUnit_add_right_of_commute hb (Commute.all _ _)
  rwa [sub_add_cancel] at e

omit [Fintype I] [CharZero k] in
theorem local_tjurina (h : Nonlinear (embedPotential F)) : IsLocalRing (T F) := by
  letI : Nontrivial (T F) := Ideal.Quotient.nontrivial (contact_proper F h)
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk (contact F)) Ideal.Quotient.mk_surjective

theorem local_koszul (h : Nonlinear (embedPotential F)) : IsLocalRing (A F) := by
  letI : IsLocalRing (T F) := local_tjurina F h
  letI : Nontrivial (A F) := ⟨⟨0,1,fun he => zero_ne_one (α := T F)
    (by simpa only [map_zero,map_one] using congrArg (quotient F) he)⟩⟩
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (quotient F a) with e|e
  · exact .inl (unit_of_quotient F a e)
  · apply Or.inr
    apply unit_of_quotient
    rwa [map_sub,map_one]

#print axioms tjurina
#print axioms local_koszul
end
end HigherReconstruction.DiagonalZero
