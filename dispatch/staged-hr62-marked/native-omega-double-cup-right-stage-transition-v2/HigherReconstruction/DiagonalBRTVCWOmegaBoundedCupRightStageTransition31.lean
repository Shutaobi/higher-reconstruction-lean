import HigherReconstruction.DiagonalBRTVCWOmegaCupTransitionRightReindex31

/-! The whole (9.1) right-operand transition square on the actual
full bounded Ω carrier. At each output arity the last cut vanishes,
the others match by castSucc, and actual normalized tensors span.
No chain rule or left-operand transition is assumed in this leaf. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open GenericRaw (RowAt insert pack pack_succ)
open GenericTensorDescend (ext_packed)
open BoundedSingularStage (Carrier idx transitionStage transition_read)
open scoped BigOperators
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B C : BoundedCoh R}

theorem boundedCupStage_transition_right31 (r s : ℤ) (t uₒ : ℕ)
    (a : Carrier k A B t r) (b : Carrier k B C uₒ s) :
    boundedCupStage31 k r s t (uₒ+1) a (transitionStage k s uₒ b) =
      transitionStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) := by
  funext n i
  cases n with
  | zero =>
    change (∑ j : Fin 1, cupCutAtArity31 k r s t (uₒ+1) 0 a (transitionStage k s uₒ b) i j) = 0
    rw [Fin.sum_univ_one]
    exact cupCutAtArity_trans_second_last31 k r s t uₒ 0 a b i
  | succ n =>
    apply ext_packed k R (A.term i) (stage k (C.term (idx (r+s) (n+1) ((t+uₒ)+1) i)) ((t+uₒ)+1)) (n+1)
    intro w x
    rw [pack_succ]
    let y := GenericRaw.pack k (A.term i) n (Fin.tail w) x
    change ((∑ j : Fin ((n+1)+1), cupCutAtArity31 k r s t (uₒ+1) (n+1)
        a (transitionStage k s uₒ b) i j) (insert k (A.term i) n (w 0) y)) =
      transitionStage k (r+s) (t+uₒ) (boundedCupStage31 k r s t uₒ a b) (n+1) i
        (insert k (A.term i) n (w 0) y)
    rw [transition_read]
    simp only [boundedCupStage31,LinearMap.sum_apply,map_sum,Finset.smul_sum]
    rw [Fin.sum_univ_castSucc,cupCutAtArity_trans_second_last31,LinearMap.zero_apply,add_zero]
    apply Finset.sum_congr rfl
    intro j _
    exact cupCutAtArity_trans_second_castSucc31 k r s t uₒ n a b i j (w 0) y

#print axioms boundedCupStage_transition_right31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
