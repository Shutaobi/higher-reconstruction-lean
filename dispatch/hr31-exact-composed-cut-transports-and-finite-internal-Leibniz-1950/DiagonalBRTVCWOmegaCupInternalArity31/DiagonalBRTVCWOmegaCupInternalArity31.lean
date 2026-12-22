import HigherReconstruction.DiagonalBRTVCWOmegaCupInternalActualCut31
import HigherReconstruction.DiagonalBRTVCWOmegaBoundedCupConvolution31

/-! The original cut Leibniz is stable under the precise dependent
arity casts of the actual bounded convolution. No replacement of
the finite sums or their range. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt)
open BoundedSingularStage (Carrier idx)
open BoundedSingularInternal (move internalStage postD preCast)
open BoundedSourceTensor (sourceD)
open BoundedInternal (internalSign)
open BoundedExterior (exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

private def cutArityMove31 (q : ℤ) (t : ℕ) (i : ℤ) {n n' : ℕ} (e : n = n')
    (a : RowAt k (A.term i) (C.term (idx q n t i)) n t) :
    RowAt k (A.term i) (C.term (idx q n' t i)) n' t :=
  cast (congrArg (fun l : ℕ => RowAt k (A.term i) (C.term (idx q l t i)) l t) e) a

private theorem boundedCupCut_internal_rebase_arity31 (r s : ℤ) (p m n t uₒ : ℕ)
    (e : p+m = n) (a : Carrier k A B t r) (b : Carrier k B C uₒ s)
    (i : ℤ) (x : stage k (A.term i) n) :
    postD k C (r+s) n (t+uₒ) i
        (cutArityMove31 k (r+s) (t+uₒ) i e (boundedCupCut31 k r s t uₒ p m a b i) x) -
        internalSign k (r+s) n • preCast k C (r+s) n (t+uₒ) i
          (cutArityMove31 k (r+s) (t+uₒ) (i+1) e (boundedCupCut31 k r s t uₒ p m a b (i+1))
            (sourceD k A n i x)) =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalRightDegree31 r s))
      (cutArityMove31 k (r+(s+1)) (t+uₒ) i e
        (boundedCupCut31 k r (s+1) t uₒ p m a (internalStage k s uₒ b) i) x) +
    exteriorSign k s •
      move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalLeftDegree31 r s))
        (cutArityMove31 k ((r+1)+s) (t+uₒ) i e
          (boundedCupCut31 k (r+1) s t uₒ p m (internalStage k r t a) b i) x) := by
  cases e
  exact boundedCupCut_internal_leibniz31 k r s p m t uₒ a b i x

theorem cupCutAtArity_internal_leibniz31 (r s : ℤ) (t uₒ n : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) (i : ℤ) (j : Fin (n+1))
    (x : stage k (A.term i) n) :
    postD k C (r+s) n (t+uₒ) i (cupCutAtArity31 k r s t uₒ n a b i j x) -
        internalSign k (r+s) n • preCast k C (r+s) n (t+uₒ) i
          (cupCutAtArity31 k r s t uₒ n a b (i+1) j (sourceD k A n i x)) =
    move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalRightDegree31 r s))
      (cupCutAtArity31 k r (s+1) t uₒ n a (internalStage k s uₒ b) i j x) +
    exteriorSign k s •
      move k C (t+uₒ) (congrArg (fun q : ℤ => idx q n (t+uₒ) i) (cupInternalLeftDegree31 r s))
        (cupCutAtArity31 k (r+1) s t uₒ n (internalStage k r t a) b i j x) :=
  boundedCupCut_internal_rebase_arity31 k r s j.val (n-j.val) n t uₒ
    (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt)) a b i x

#print axioms cupCutAtArity_internal_leibniz31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
