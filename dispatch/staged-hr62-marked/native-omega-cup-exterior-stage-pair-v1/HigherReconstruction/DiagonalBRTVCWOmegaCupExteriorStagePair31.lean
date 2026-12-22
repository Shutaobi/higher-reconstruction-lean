import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorBoundedCut31
import HigherReconstruction.DiagonalBRTVCWOmegaCupExteriorStageEndpoints31

/-! The two genuine exterior cup contributions at the two promoted
addresses of an existing Fin(n+1) cut. The old and new indices are
the actual bounded convolution indices. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open GenericTensorDescend (coface)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move move_comp)
open BoundedSingularExterior (exteriorCast exteriorStage)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

def exteriorCupRowAt31 (q : ℤ) (n t : ℕ) (i : ℤ)
    (f : RowAt k (A.term i) (C.term (idx q n t i)) n t) :
    RowAt k (A.term i) (C.term (idx (q+1) (n+1) t i)) (n+1) t :=
  exteriorSign k q • (exteriorCast k C q n t i).comp (coface k R (A.term i) n t f)

private theorem boundedCupCut_exterior_rebased31 (r s : ℤ) (p m n t uₒ : ℕ) (e : p+m = n)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (x : stage k (A.term i) (n+1)) :
    exteriorCupRowAt31 k (r+s) n (t+uₒ) i
      (cupRowRebaseBoth31 k (r+s) i e (rfl : t+uₒ=t+uₒ) (boundedCupCut31 k r s t uₒ p m a b i)) x =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q (n+1) (t+uₒ) i) (cupInternalRightDegree31 r s))
      (cupRowRebaseBoth31 k (r+(s+1)) i (congrArg Nat.succ e) (rfl : t+uₒ=t+uₒ)
        (boundedCupCut31 k r (s+1) t uₒ p (m+1) a (exteriorStage k s uₒ b) i) x) +
    exteriorSign k s • move k C (t+uₒ)
      (congrArg (fun q : ℤ => idx q (n+1) (t+uₒ) i) (cupInternalLeftDegree31 r s))
      (cupRowRebaseBoth31 k ((r+1)+s) i
        ((prefixAritySwap31 p m).trans (congrArg Nat.succ e)) (rfl : t+uₒ=t+uₒ)
        (boundedCupCut31 k (r+1) s t uₒ (p+1) m (exteriorStage k r t a) b i) x) := by
  cases e
  let eₙ := prefixAritySwap31 p m
  let Q := (r+1)+s
  let T := t+uₒ
  let f := boundedCupCut31 k (r+1) s t uₒ (p+1) m (exteriorStage k r t a) b i
  let hd := congrArg (fun q : ℤ => idx q ((p+m)+1) T i) (cupInternalLeftDegree31 r s)
  let hn := congrArg (fun j : ℕ => idx Q j T i) eₙ
  have hf : cupRowRebaseBoth31 k Q i eₙ (rfl : T=T) f x =
      move k C T hn (f (arityCast31 k (A.term i) eₙ.symm x)) :=
    cut_arity_degree_cast_apply31 k (rfl : Q=Q) eₙ T i f x
  have hf' : move k C T hd (cupRowRebaseBoth31 k Q i eₙ (rfl : T=T) f x) =
      move k C T (congrArg₂ (fun q j => idx q j T i) (cupInternalLeftDegree31 r s) eₙ)
        (f (arityCast31 k (A.term i) eₙ.symm x)) :=
    (congrArg (move k C T hd) hf).trans (move_comp k C T hn hd _)
  change boundedCupCutExterior31 k r s p m t uₒ a b i x =
    move k C T (congrArg (fun q : ℤ => idx q ((p+m)+1) T i) (cupInternalRightDegree31 r s))
      (boundedCupCut31 k r (s+1) t uₒ p (m+1) a (exteriorStage k s uₒ b) i x) +
    exteriorSign k s • move k C T hd (cupRowRebaseBoth31 k Q i eₙ (rfl : T=T) f x)
  rw [hf']
  exact boundedCupCut_exterior_leibniz31 k r s p m t uₒ a b i x

theorem cupCutAtArity_exterior_pair31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (j : Fin (n+1))
    (x : stage k (A.term i) (n+1)) :
    exteriorCupRowAt31 k (r+s) n (t+uₒ) i (cupCutAtArity31 k r s t uₒ n a b i j) x =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q (n+1) (t+uₒ) i) (cupInternalRightDegree31 r s))
      (cupCutAtArity31 k r (s+1) t uₒ (n+1) a (exteriorStage k s uₒ b) i j.castSucc x) +
    exteriorSign k s • move k C (t+uₒ)
      (congrArg (fun q : ℤ => idx q (n+1) (t+uₒ) i) (cupInternalLeftDegree31 r s))
      (cupCutAtArity31 k (r+1) s t uₒ (n+1) (exteriorStage k r t a) b i j.succ x) := by
  rw [cupCutAtArity_exterior_right_rebase31,cupCutAtArity_exterior_left_rebase31]
  exact boundedCupCut_exterior_rebased31 k r s j.val (n-j.val) n t uₒ
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) a b i x

#print axioms cupCutAtArity_exterior_pair31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
