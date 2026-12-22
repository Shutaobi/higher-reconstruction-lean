import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocInnerSum31
import HigherReconstruction.DiagonalBRTVCWOmegaCupAssocBoundedTripleRead31

/-! Expanding either parenthesized actual bounded cup gives its
true double Fin sum of ordered native three-cut terms. No
permutation or support hypothesis is used to expand these sums. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedSingularStage (Carrier idx)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C D : BoundedCoh R}

theorem tripleLeftArity31 (n : ℕ) (j : Fin (n+1)) (z : Fin (j.val+1)) :
    (z.val+(j.val-z.val))+(n-j.val)=n :=
  (congrArg (fun w : ℕ => w+(n-j.val)) (Nat.add_sub_of_le (Nat.le_of_lt_succ z.isLt))).trans
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

theorem tripleRightArity31 (n : ℕ) (j : Fin (n+1)) (z : Fin ((n-j.val)+1)) :
    j.val+(z.val+((n-j.val)-z.val))=n :=
  (congrArg (fun w : ℕ => j.val+w) (Nat.add_sub_of_le (Nat.le_of_lt_succ z.isLt))).trans
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))

private theorem boundedCupTripleLeft_reindex31 (r s q : ℤ) (p m l j n t uₒ v : ℕ)
    (e : p+m=j) (ej : j+l=n)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    cupRowRebaseBoth31 k ((r+s)+q) i ej (rfl : (t+uₒ)+v=(t+uₒ)+v)
      ((cupOutCast31 k D (r+s) q j l (t+uₒ) v i).comp
        (cupRow31 k (r+s) q
          (cupRowRebaseBoth31 k (r+s) i e (rfl : t+uₒ=t+uₒ) (boundedCupCut31 k r s t uₒ p m a b i))
          (c l (idx (r+s) j (t+uₒ) i)))) =
    cupRowRebaseBoth31 k ((r+s)+q) i ((congrArg (fun w : ℕ => w+l) e).trans ej)
      (rfl : (t+uₒ)+v=(t+uₒ)+v) (boundedCupTripleLeft31 k r s q p m l t uₒ v a b c i) := by
  cases e
  rfl

private theorem boundedCupTripleRight_reindex31 (r s q : ℤ) (p m l j n t uₒ v : ℕ)
    (e : m+l=j) (ej : p+j=n)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    cupRowRebaseBoth31 k (r+(s+q)) i ej (rfl : t+(uₒ+v)=t+(uₒ+v))
      ((cupOutCast31 k D r (s+q) p j t (uₒ+v) i).comp
        (cupRow31 k r (s+q) (a p i) (cupRowRebaseBoth31 k (s+q) (idx r p t i) e
          (rfl : uₒ+v=uₒ+v) (boundedCupCut31 k s q uₒ v m l b c (idx r p t i))))) =
    cupRowRebaseBoth31 k (r+(s+q)) i ((congrArg (fun w : ℕ => p+w) e).trans ej)
      (rfl : t+(uₒ+v)=t+(uₒ+v)) (boundedCupTripleRight31 k r s q p m l t uₒ v a b c i) := by
  cases e
  rfl

theorem boundedCupTripleLeft_sum31 (r s q : ℤ) (t uₒ v n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    boundedCupStage31 k (r+s) q (t+uₒ) v (boundedCupStage31 k r s t uₒ a b) c n i =
      ∑ j : Fin (n+1), ∑ z : Fin (j.val+1),
        cupRowRebaseBoth31 k ((r+s)+q) i (tripleLeftArity31 n j z) (rfl : (t+uₒ)+v=(t+uₒ)+v)
          (boundedCupTripleLeft31 k r s q z.val (j.val-z.val) (n-j.val) t uₒ v a b c i) := by
  unfold boundedCupStage31
  apply Finset.sum_congr rfl
  intro j _
  let e : j.val+(n-j.val)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  change cupRowRebaseBoth31 k ((r+s)+q) i e (rfl : (t+uₒ)+v=(t+uₒ)+v)
    ((cupOutCast31 k D (r+s) q j.val (n-j.val) (t+uₒ) v i).comp
      (cupRow31 k (r+s) q (∑ z : Fin (j.val+1), cupCutAtArity31 k r s t uₒ j.val a b i z)
        (c (n-j.val) (idx (r+s) j.val (t+uₒ) i)))) = _
  rw [cupRow_sum_left31,cupRow_post_sum31,cupRowRebaseBoth_sum31]
  apply Finset.sum_congr rfl
  intro z _
  exact boundedCupTripleLeft_reindex31 k r s q z.val (j.val-z.val) (n-j.val) j.val n t uₒ v
    (Nat.add_sub_of_le (Nat.le_of_lt_succ z.isLt)) e a b c i

theorem boundedCupTripleRight_sum31 (r s q : ℤ) (t uₒ v n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (c : Carrier k C D v q) (i : ℤ) :
    boundedCupStage31 k r (s+q) t (uₒ+v) a (boundedCupStage31 k s q uₒ v b c) n i =
      ∑ j : Fin (n+1), ∑ z : Fin ((n-j.val)+1),
        cupRowRebaseBoth31 k (r+(s+q)) i (tripleRightArity31 n j z) (rfl : t+(uₒ+v)=t+(uₒ+v))
          (boundedCupTripleRight31 k r s q j.val z.val ((n-j.val)-z.val) t uₒ v a b c i) := by
  unfold boundedCupStage31
  apply Finset.sum_congr rfl
  intro j _
  let e : j.val+(n-j.val)=n := Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)
  change cupRowRebaseBoth31 k (r+(s+q)) i e (rfl : t+(uₒ+v)=t+(uₒ+v))
    ((cupOutCast31 k D r (s+q) j.val (n-j.val) t (uₒ+v) i).comp
      (cupRow31 k r (s+q) (a j.val i)
        (∑ z : Fin ((n-j.val)+1), cupCutAtArity31 k s q uₒ v (n-j.val) b c (idx r j.val t i) z))) = _
  rw [cupRow_sum_right31,cupRow_post_sum31,cupRowRebaseBoth_sum31]
  apply Finset.sum_congr rfl
  intro z _
  exact boundedCupTripleRight_reindex31 k r s q j.val z.val ((n-j.val)-z.val) (n-j.val) n t uₒ v
    (Nat.add_sub_of_le (Nat.le_of_lt_succ z.isLt)) e a b c i

#print axioms boundedCupTripleLeft_sum31
#print axioms boundedCupTripleRight_sum31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
