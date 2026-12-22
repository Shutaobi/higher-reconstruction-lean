import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionZeroCuts31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupRightTransition31

/-! The genuine right-transition square for each nonterminal cut
after reindexing j ↦ j.castSucc in the actual fixed-arity sum. The
proof is indexed by p+m=n so the transport is the one used by the
published normalized carrier, not a hand-chosen degree equality. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert)
open BoundedExterior (exteriorSign)
open BoundedSingularStage (Carrier idx transitionStage stageCast)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def cupArityRebase31 {p n : ℕ} (q i : ℤ) (v : ℕ) (e : p = n)
    (f : RowAt k (A.term i) (C.term (idx q p v i)) p v) :
    RowAt k (A.term i) (C.term (idx q n v i)) n v :=
  cast (congrArg (fun z : ℕ => RowAt k (A.term i) (C.term (idx q z v i)) z v) e) f

theorem boundedCupCut_arity_rebase_eq31 (r s : ℤ) (t uₒ : ℕ)
    {p p' m m' n : ℕ} (hp : p = p') (hm : m = m')
    (e : p+m = n) (e' : p'+m' = n)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) :
    cupArityRebase31 k (r+s) i (t+uₒ) e (boundedCupCut31 k r s t uₒ p m a b i) =
      cupArityRebase31 k (r+s) i (t+uₒ) e' (boundedCupCut31 k r s t uₒ p' m' a b i) := by
  cases hp
  cases hm
  rfl

theorem boundedCupCut_rebased_trans_second_read31 (r s : ℤ) (t uₒ p m n : ℕ)
    (e : p+m = n) (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (c : R) (x : stage k (A.term i) n) :
    cupArityRebase31 k (r+s) i ((t+uₒ)+1) (congrArg Nat.succ e)
      (boundedCupCut31 k r s t (uₒ+1) p (m+1) a (transitionStage k s uₒ b) i)
      (insert k (A.term i) n c x) =
      exteriorSign k (r+s) • stageCast k C (r+s) n (t+uₒ) i
        (insert k (C.term (idx (r+s) n (t+uₒ) i)) (t+uₒ) c
          (cupArityRebase31 k (r+s) i (t+uₒ) e (boundedCupCut31 k r s t uₒ p m a b i) x)) := by
  cases e
  exact boundedCupCut_trans_second_read31 k r s t uₒ p m a b i c x

theorem cupCutAtArity_trans_second_castSucc31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ)
    (j : Fin (n+1)) (c : R) (x : stage k (A.term i) n) :
    cupCutAtArity31 k r s t (uₒ+1) (n+1) a (transitionStage k s uₒ b) i j.castSucc
      (insert k (A.term i) n c x) =
      exteriorSign k (r+s) • stageCast k C (r+s) n (t+uₒ) i
        (insert k (C.term (idx (r+s) n (t+uₒ) i)) (t+uₒ) c
          (cupCutAtArity31 k r s t uₒ n a b i j x)) := by
  let e : j.val + (n-j.val) = n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  let e' : j.castSucc.val + ((n+1)-j.castSucc.val) = n+1 :=
    Nat.add_sub_of_le (Nat.le_of_lt_succ j.castSucc.isLt)
  have hcut : cupCutAtArity31 k r s t (uₒ+1) (n+1) a (transitionStage k s uₒ b) i j.castSucc =
      cupArityRebase31 k (r+s) i ((t+uₒ)+1) (congrArg Nat.succ e)
        (boundedCupCut31 k r s t (uₒ+1) j.val ((n-j.val)+1) a (transitionStage k s uₒ b) i) :=
    boundedCupCut_arity_rebase_eq31 k r s t (uₒ+1) (rfl : j.castSucc.val = j.val)
      (cupCut_right_arity_succ31 n j) e' (congrArg Nat.succ e) a (transitionStage k s uₒ b) i
  rw [hcut]
  exact boundedCupCut_rebased_trans_second_read31 k r s t uₒ j.val (n-j.val) n e a b i c x

#print axioms cupArityRebase31
#print axioms boundedCupCut_arity_rebase_eq31
#print axioms boundedCupCut_rebased_trans_second_read31
#print axioms cupCutAtArity_trans_second_castSucc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
