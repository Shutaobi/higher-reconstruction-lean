import HigherReconstruction.HHBarCharSplice
/-! Parities for a general (not necessarily homogeneous) chain,
including both suspended endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Splice
variable (D : RawDG k g)
set_option maxHeartbeats 900000


theorem gamma_mul (g : A → ℤ) (v w : V k A) :
    parity g (v*w) = parity g v * parity g w := by
  induction v using word_ind with
  | zero => simp
  | add x y h j => simp only [map_add,add_mul,h,j]
  | smul r x h => simp only [map_smul,smul_mul_assoc,h]
  | basis s =>
    induction s with
    | nil => rw [word_nil,one_mul,parity_one,one_mul]
    | cons i s h =>
      rw [show word (k:=k) (i::s) = letter (letter₀ k i) * word s by
        rw [letter₀,letter_single,one_smul,← word_append]; rfl]
      rw [mul_assoc,parity_first,parity_first,h,neg_mul,mul_assoc]

theorem gamma_mix (v : V k A) (a : L k A) (w : V k A) :
    parity g (mix D v a w) = mix D (parity g v) (-θ g 1 a) (parity g w) := by
  induction v using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,LinearMap.add_apply,h,j]
  | smul r u h => simp only [map_smul,LinearMap.smul_apply,h]
  | empty => simp [parity_one]
  | snoc u b =>
    induction w using by_first with
    | zero => simp
    | add v w h j => simp only [map_add,h,j]
    | smul r v h => simp only [map_smul,h]
    | empty => simp [parity_one]
    | cons c w =>
      rw [mix_cell,gamma_mul,parity_last,parity_first,parity_first]
      simp only [map_neg,LinearMap.neg_apply,mix_cell,neg_neg,mul_neg,theta_mul]

variable {D}
theorem gamma_eval (z : D.bar.cycles p) {v : V k A} (hv : v ∈ AtLeast k A 2) :
    θ g 1 (coeval z v) = koszulSign k (p+1) • coeval z (parity g v) := by
  apply on_cells (P:=fun w => θ g 1 (coeval z w) =
    koszulSign k (p+1) • coeval z (parity g w)) v hv
  · simp
  · intro u v h j; rw [map_add,map_add,h,j,map_add,map_add,smul_add]
  · intro r v h; rw [map_smul,map_smul,h,map_smul,map_smul,smul_comm]
  · intro a w b
    rw [parity_last,parity_first,neg_mul,neg_neg,coeval,eval_cell,eval_cell,
      theta_mul,theta_mul,theta_comm,symbol_sign,map_smul,LinearMap.smul_apply,map_smul]

#print axioms gamma_mix
#print axioms gamma_eval
end Splice
end HigherReconstruction.Characteristic.DiagonalBar
