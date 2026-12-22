import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionLeftReindex31

/-! The whole (9.1) left-operand transition square on the actual
full bounded carrier. For each arity the first cut is zero and the
remaining Fin.succ cuts preserve the same first letter. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert pack pack_succ)
open GenericTensorDescend (ext_packed)
open BoundedSingularStage (Carrier idx transitionStage transition_read)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupStage_transition_left31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    cupStageRebase31 k (r+s) (prefixAritySwap31 t uₒ)
      (boundedCupStage31 k r s (t+1) uₒ (transitionStage k r t a) b) =
        transitionStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) := by
  funext n i
  rw [cupStageRebase_at31]
  cases n with
  | zero =>
    change cupRowRebaseBoth31 k (r+s) i (rfl : (0:ℕ)=0) (prefixAritySwap31 t uₒ)
      (∑ j : Fin 1, cupCutAtArity31 k r s (t+1) uₒ 0 (transitionStage k r t a) b i j) = 0
    rw [cupRowRebaseBoth_sum31,Fin.sum_univ_one,cupCutAtArity_trans_first_zero31]
    exact cupRowRebaseBoth_zero31 k A C (r+s) i (rfl : (0:ℕ)=0) (prefixAritySwap31 t uₒ)
  | succ n =>
    apply ext_packed k R (A.term i) (stage k (C.term (idx (r+s) (n+1) ((t+uₒ)+1) i)) ((t+uₒ)+1)) (n+1)
    intro w x
    rw [pack_succ]
    let y := GenericRaw.pack k (A.term i) n (Fin.tail w) x
    change (cupRowRebaseBoth31 k (r+s) i (rfl : n+1=n+1) (prefixAritySwap31 t uₒ)
        (∑ j : Fin ((n+1)+1), cupCutAtArity31 k r s (t+1) uₒ (n+1)
          (transitionStage k r t a) b i j)) (insert k (A.term i) n (w 0) y) =
      transitionStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) (n+1) i
        (insert k (A.term i) n (w 0) y)
    rw [cupRowRebaseBoth_sum31,transition_read]
    simp only [boundedCupStage31,LinearMap.sum_apply,map_sum,Finset.smul_sum]
    rw [Fin.sum_univ_succ,cupCutAtArity_trans_first_zero31,
      cupRowRebaseBoth_zero31 k A C (r+s) i (rfl : n+1=n+1) (prefixAritySwap31 t uₒ),
      LinearMap.zero_apply,zero_add]
    apply Finset.sum_congr rfl
    intro j _
    exact cupCutAtArity_trans_first_succ31 k r s t uₒ n a b i j (w 0) y

#print axioms boundedCupStage_transition_left31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
