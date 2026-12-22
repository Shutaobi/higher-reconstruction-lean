import HigherReconstruction.DiagonalPositiveReduction
import HigherReconstruction.DiagonalPositiveWords

/-!
# The ideal, not only each individual element, is nilpotent

Filtration by image of cycles admitting representatives with at least r
exterior factors. No finite-length assumption on the Tjurina algebra.
-/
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

abbrev positive : Ideal (A F) := RingHom.ker (quotient F)

def stage (r : ℕ) : Ideal (A F) where
  carrier := {a | ∃ x : Z F, cls0 F x = a ∧ High r x.val.val}
  zero_mem' := ⟨0,map_zero _,High.zero⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl,hx⟩ ⟨y,rfl,hy⟩
    exact ⟨x+y,map_add _ x y,hx.add hy⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl,hx⟩
    obtain ⟨z,rfl⟩ := (exacts (complex F) 0).mkQ_surjective a
    have hh := (High.all z.val.val).mul hx
    rw [zero_add] at hh
    exact ⟨wedgeCycle F z x,(cls_mul F z x).symm,hh⟩

theorem positive_le : positive F ≤ stage F 1 := by
  intro a ha
  obtain ⟨x,rfl,hx⟩ := positive_representative F a ha
  exact ⟨x,rfl,High.of_aug hx⟩

theorem stage_mul (r s : ℕ) : stage F r * stage F s ≤ stage F (r+s) := by
  apply Ideal.mul_le.2
  rintro _ ⟨x,rfl,hx⟩ _ ⟨y,rfl,hy⟩
  exact ⟨wedgeCycle F x y,(cls_mul F x y).symm,hx.mul hy⟩

theorem positive_pow_le (r : ℕ) : positive F ^ r ≤ stage F r := by
  induction r with
  | zero =>
    intro x _
    exact ⟨pick (complex F) 0 x,cls_pick x,High.all _⟩
  | succ r ih =>
    rw [pow_succ]
    exact le_trans (mul_le_mul' ih (positive_le F)) (stage_mul F r 1)

theorem positive_pow (r : ℕ) (hr : Fintype.card (Option I) < r) : positive F ^ r = ⊥ := by
  apply le_bot_iff.mp
  intro a ha
  obtain ⟨x,rfl,hx⟩ := positive_pow_le F r ha
  have h : x = 0 := by_value F (hx.end_zero hr)
  rw [h,map_zero]
  exact Submodule.zero_mem _

theorem positive_nilpotent : IsNilpotent (positive F) :=
  ⟨Fintype.card (Option I) + 1,positive_pow F _ (Nat.lt_succ_self _)⟩

#print axioms stage_mul
#print axioms positive_pow
#print axioms positive_nilpotent
end
end HigherReconstruction.DiagonalZero
