import HigherReconstruction.HHBarUnfoldMaps
import HigherReconstruction.HHBarUnfoldCollapse
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
set_option linter.unusedSectionVars false
set_option maxHeartbeats 650000
variable {k A B C : Type*} [Field k]
    {d : Bool} {g : A → ℤ} {h : B → ℤ} {p q i n : ℤ}

/-! Blockwise comparison: the multiplicative expansion along any single
ordered partition has the same signed collapse as expansion before lifting.
Then sum over all partitions. -/

variable {f : List A → Letters k B}

theorem Parity.blocks (hf : Parity g h 0 f) (d : Bool) (L : List (List (A × ℤ))) :
    (L.map (letter ∘ lift d g h 0 f)).prod ∈
      Bi k d h (origin g L.flatten) (charge d L.flatten) := by
  induction L with
  | nil => exact bi_word d h []
  | cons v L ih =>
    rw [List.map_cons, List.prod_cons, List.flatten_cons, origin_append, charge_append]
    have hv := hf.bi d v
    rw [add_zero] at hv
    exact bi_mul hv ih

theorem Parity.collapse_blocks (hf : Parity g h 0 f) (d : Bool) (L : List (List (A × ℤ))) :
    collapse d h (L.map (letter ∘ lift d g h 0 f)).prod =
    koszulSign k (cross d g L.flatten) •
      ((L.map (List.map Prod.fst)).map (letter ∘ f)).prod := by
  induction L with
  | nil => simp [cross, sign_zero]
  | cons v L ih =>
    have hv := hf.bi d v
    rw [add_zero] at hv
    rw [List.map_cons, List.prod_cons, Function.comp_apply,
      collapse_mul hv (hf.blocks d L), collapse_letter, forget_lift, map_smul, ih,
      List.flatten_cons, cross_append, List.map_cons, List.map_cons, List.prod_cons,
      Function.comp_apply, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul,
      koszulSign_add, koszulSign_add, mul_comm _ (koszulSign k (charge d v * origin g L.flatten)),
      mul_assoc]

theorem Parity.collapse_expand (hf : Parity g h 0 f) (d : Bool)
    (x : Words k (A × ℤ)) :
    collapse d h (expand (lift d g h 0 f) x) = expand f (collapse d g x) := by
  have e : (collapse d h).comp (expand (lift d g h 0 f)) = (expand f).comp (collapse d g) := by
    apply ext_word
    intro w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, expand_word, collapse_word, map_smul,
      expand_word, cuts_map, List.map_map]
    apply mapped_sum
    intro L hL
    exact (cut_blocks hL).1 ▸ hf.collapse_blocks d L
  exact LinearMap.congr_fun e x

#print axioms Parity.collapse_blocks
#print axioms Parity.collapse_expand
end HigherReconstruction.Characteristic.Unfold
