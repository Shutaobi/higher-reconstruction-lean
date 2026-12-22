import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionZeroCuts31
import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionLeftReindex31
import HigherReconstruction.DiagonalBRTVCWBoundedSingularExterior

/-! The original convolution arity reindexing for the exterior
differential: the last right cut and the first left cut are zero.
The surviving cuts are literally castSucc and succ of the old
Fin(n+1), with their original transports. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularExterior (exteriorStage)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private theorem exterior_cast_cut_zero31 (A C : BoundedCoh R) (q i : ℤ) (v : ℕ)
    {m n : ℕ} (h : m = n) :
    cast (congrArg (fun a : ℕ => RowAt k (A.term i) (C.term (idx q a v i)) a v) h)
      (0 : RowAt k (A.term i) (C.term (idx q m v i)) m v) = 0 := by
  cases h
  rfl

theorem cupCutAtArity_exterior_first_zero31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupCutAtArity31 k (r+1) s t uₒ n (exteriorStage k r t a) b i 0 = 0 := by
  let j : Fin (n+1) := 0
  have hj : j.val = 0 := by simp [j]
  have hz : boundedCupCut31 k (r+1) s t uₒ j.val (n-j.val) (exteriorStage k r t a) b i = 0 := by
    rw [hj]
    simp only [boundedCupCut31,exteriorStage,cupRow_zero_left31,LinearMap.comp_zero]
  unfold cupCutAtArity31
  rw [hz]
  exact exterior_cast_cut_zero31 k A C ((r+1)+s) i (t+uₒ)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem cupCutAtArity_exterior_second_last31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupCutAtArity31 k r (s+1) t uₒ n a (exteriorStage k s uₒ b) i (Fin.last n) = 0 := by
  have hz : boundedCupCut31 k r (s+1) t uₒ (Fin.last n).val (n-(Fin.last n).val)
      a (exteriorStage k s uₒ b) i = 0 := by
    have he : n-(Fin.last n).val = 0 := Nat.sub_self n
    rw [he]
    simp only [boundedCupCut31,exteriorStage,cupRow_zero_right31,LinearMap.comp_zero]
  unfold cupCutAtArity31
  rw [hz]
  exact exterior_cast_cut_zero31 k A C (r+(s+1)) i (t+uₒ)
    (Nat.add_sub_of_le (Nat.le_of_lt_succ (Fin.last n).isLt))

theorem cupCutAtArity_exterior_right_rebase31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (j : Fin (n+1)) :
    cupCutAtArity31 k r (s+1) t uₒ (n+1) a (exteriorStage k s uₒ b) i j.castSucc =
      cupRowRebaseBoth31 k (r+(s+1)) i
        (congrArg Nat.succ (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))) (rfl : t+uₒ=t+uₒ)
        (boundedCupCut31 k r (s+1) t uₒ j.val ((n-j.val)+1) a (exteriorStage k s uₒ b) i) := by
  exact boundedCupCut_both_rebase_eq31 k r (s+1) t uₒ (rfl : j.castSucc.val = j.val)
    (cupCut_right_arity_succ31 n j) (Nat.add_sub_of_le (Nat.le_of_lt_succ j.castSucc.isLt))
      (congrArg Nat.succ (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))) rfl a (exteriorStage k s uₒ b) i

theorem cupCutAtArity_exterior_left_rebase31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (j : Fin (n+1)) :
    cupCutAtArity31 k (r+1) s t uₒ (n+1) (exteriorStage k r t a) b i j.succ =
      cupRowRebaseBoth31 k ((r+1)+s) i
        ((prefixAritySwap31 j.val (n-j.val)).trans
          (congrArg Nat.succ (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)))) (rfl : t+uₒ=t+uₒ)
        (boundedCupCut31 k (r+1) s t uₒ (j.val+1) (n-j.val) (exteriorStage k r t a) b i) := by
  exact boundedCupCut_both_rebase_eq31 k (r+1) s t uₒ (rfl : j.succ.val = j.val+1)
    (cupCut_left_arity_succ31 n j) (Nat.add_sub_of_le (Nat.le_of_lt_succ j.succ.isLt))
      ((prefixAritySwap31 j.val (n-j.val)).trans
        (congrArg Nat.succ (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)))) rfl (exteriorStage k r t a) b i

#print axioms cupCutAtArity_exterior_first_zero31
#print axioms cupCutAtArity_exterior_second_last31
#print axioms cupCutAtArity_exterior_right_rebase31
#print axioms cupCutAtArity_exterior_left_rebase31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
