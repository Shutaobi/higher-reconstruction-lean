import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupCut31

/-! The finite arity convolution of the literal positive and zero cuts.
At fixed output arity n, j ranges over all p with p+m=n. Since
bounded source and target stages are already the original normalized
ones, this construction needs no new truncation or support choice.
Compatibility with the two differentials and Ω transitions is not
asserted by this carrier-only leaf. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def cupCutAtArity31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (j : Fin (n+1)) :
    RowAt k (A.term i) (C.term (idx (r+s) n (t+uₒ) i)) n (t+uₒ) := by
  have e : j.val + (n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  exact cast (congrArg (fun l : ℕ =>
    RowAt k (A.term i) (C.term (idx (r+s) l (t+uₒ) i)) l (t+uₒ)) e)
    (boundedCupCut31 k r s t uₒ j.val (n-j.val) a b i)

def boundedCupStage31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    Carrier k A C (t+uₒ) (r+s) :=
  fun n i => ∑ j : Fin (n+1), cupCutAtArity31 k r s t uₒ n a b i j

#print axioms cupCutAtArity31
#print axioms boundedCupStage31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
