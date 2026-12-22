import HigherReconstruction.DiagonalBRTVCWOmegaCupStageRebase31

/-! Shift each genuine nonzero left Ω cut by Fin.succ in the real
bounded convolution. The source and target arity rebase and target
cochain term comparison are the already checked original ones. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx transitionStage stageCast)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupCut_both_rebase_eq31 (r s : ℤ) (t uₒ : ℕ)
    {p p' m m' n v : ℕ} (hp : p = p') (hm : m = m')
    (e : p+m = n) (e' : p'+m' = n) (hv : t+uₒ = v)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupRowRebaseBoth31 k (r+s) i e hv (boundedCupCut31 k r s t uₒ p m a b i) =
      cupRowRebaseBoth31 k (r+s) i e' hv (boundedCupCut31 k r s t uₒ p' m' a b i) := by
  cases hp
  cases hm
  rfl

theorem boundedCupCut_rebased_trans_first_read31 (r s : ℤ) (t uₒ p m n : ℕ)
    (e : p+m = n) (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (c : R) (x : stage k (A.term i) n) :
    cupRowRebaseBoth31 k (r+s) i ((prefixAritySwap31 p m).trans (congrArg Nat.succ e))
      (prefixAritySwap31 t uₒ)
      (boundedCupCut31 k r s (t+1) uₒ (p+1) m (transitionStage k r t a) b i)
      (insert k (A.term i) n c x) =
      exteriorSign k (r+s) • stageCast k C (r+s) n (t+uₒ) i
        (insert k (C.term (idx (r+s) n (t+uₒ) i)) (t+uₒ) c
          (cupRowRebaseBoth31 k (r+s) i e (rfl : t+uₒ = t+uₒ)
            (boundedCupCut31 k r s t uₒ p m a b i) x)) := by
  cases e
  rw [cupRowRebaseBoth_apply31]
  exact boundedCupCut_trans_first_read31 k r s t uₒ p m a b i c x

theorem cupCutAtArity_trans_first_succ31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (j : Fin (n+1)) (c : R) (x : stage k (A.term i) n) :
    cupRowRebaseBoth31 k (r+s) i (rfl : n+1=n+1) (prefixAritySwap31 t uₒ)
      (cupCutAtArity31 k r s (t+1) uₒ (n+1) (transitionStage k r t a) b i j.succ)
      (insert k (A.term i) n c x) =
      exteriorSign k (r+s) • stageCast k C (r+s) n (t+uₒ) i
        (insert k (C.term (idx (r+s) n (t+uₒ) i)) (t+uₒ) c
          (cupCutAtArity31 k r s t uₒ n a b i j x)) := by
  let e : j.val+(n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  let e' : j.succ.val+((n+1)-j.succ.val) = n+1 :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ j.succ.isLt)
  let z := boundedCupCut31 k r s (t+1) uₒ j.succ.val ((n+1)-j.succ.val)
    (transitionStage k r t a) b i
  have hcut : cupCutAtArity31 k r s (t+1) uₒ (n+1) (transitionStage k r t a) b i j.succ =
      cupRowRebaseBoth31 k (r+s) i e' (rfl : (t+1)+uₒ=(t+1)+uₒ) z := rfl
  rw [hcut,cupRowRebaseBoth_after_arity31]
  have hmove := boundedCupCut_both_rebase_eq31 k r s (t+1) uₒ
    (rfl : j.succ.val = j.val+1) (cupCut_left_arity_succ31 n j) e'
    ((prefixAritySwap31 j.val (n-j.val)).trans (congrArg Nat.succ e)) (prefixAritySwap31 t uₒ)
    (transitionStage k r t a) b i
  change (cupRowRebaseBoth31 k (r+s) i e' (prefixAritySwap31 t uₒ) z)
    (insert k (A.term i) n c x) = _
  rw [show cupRowRebaseBoth31 k (r+s) i e' (prefixAritySwap31 t uₒ) z = _ from hmove]
  exact boundedCupCut_rebased_trans_first_read31 k r s t uₒ j.val (n-j.val) n e a b i c x

#print axioms boundedCupCut_both_rebase_eq31
#print axioms boundedCupCut_rebased_trans_first_read31
#print axioms cupCutAtArity_trans_first_succ31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
