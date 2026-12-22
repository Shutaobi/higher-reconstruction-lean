import HigherReconstruction.HHBarCharBiActions

/-!
Unsuspending the arity equation at a Hochschild cocycle uses both cuts.
The following two projections of deconcatenation retain the first and
last letter respectively, even on length-one inputs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


theorem core_one : corestrict (1 : V k A) = 0 := by rw [← word_nil,corestrict_word]

theorem deconcat_snoc (a : L k A) (w : V k A) :
    deconcat (w * letter a) = (w * letter a) ⊗ₜ[k] (1 : V k A) +
      TensorProduct.map LinearMap.id (BarMarked.rightMul (letter a)) (deconcat w) := by
  rw [deconcat_mul,deconcat_letter,map_add,cutL,cutR,TensorProduct.map_tmul,
    TensorProduct.map_tmul,leftMul_apply,leftMul_apply,mul_one,
    LinearMap.id_apply,LinearMap.id_apply]
  abel

theorem cut_first (a : L k A) (w : V k A) :
    TensorProduct.map corestrict LinearMap.id (deconcat (letter a * w)) =
      a ⊗ₜ[k] w := by
  induction w using by_first with
  | zero => simp
  | add u v h j => simp only [mul_add,map_add,h,j,TensorProduct.tmul_add]
  | smul r v h => simp only [mul_smul_comm,map_smul,h,TensorProduct.tmul_smul]
  | empty =>
    rw [mul_one,deconcat_letter,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
      core_one,cogenerator,TensorProduct.zero_tmul,zero_add,LinearMap.id_apply]
  | cons b v =>
    have h : corestrict.comp ((BarMarked.leftMul (letter a)).comp (BarMarked.leftMul (letter b))) = 0 := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,leftMul_apply,leftMul_apply,core_first,
        map_mul,counit_letter,zero_mul,zero_smul,LinearMap.zero_apply]
    rw [deconcat_letter_mul,deconcat_letter_mul,map_add,map_add,map_add,
      TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      core_one,TensorProduct.zero_tmul,zero_add,LinearMap.mul_apply',mul_one,cogenerator,
      LinearMap.id_apply,LinearMap.id_apply]
    have z : TensorProduct.map corestrict (LinearMap.id : Op k A)
        (cutL (letter a) (cutL (letter b) (deconcat v))) = 0 := by
      rw [cutL,cutL,← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _) (deconcat v),
        ← TensorProduct.map_comp,← LinearMap.comp_apply,← TensorProduct.map_comp,h,
        TensorProduct.map_zero_left,LinearMap.zero_apply]
    exact add_eq_left.mpr z

theorem cut_last (a : L k A) (w : V k A) :
    TensorProduct.map LinearMap.id corestrict (deconcat (w * letter a)) =
      w ⊗ₜ[k] a := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [add_mul,map_add,h,j,TensorProduct.add_tmul]
  | smul r v h => simp only [smul_mul_assoc,map_smul,h,TensorProduct.smul_tmul']
  | empty =>
    rw [one_mul,deconcat_letter,map_add,TensorProduct.map_tmul,TensorProduct.map_tmul,
      core_one,cogenerator,TensorProduct.tmul_zero,add_zero,LinearMap.id_apply]
  | snoc v b =>
    have h : corestrict.comp ((BarMarked.rightMul (letter a)).comp (BarMarked.rightMul (letter b))) = 0 := by
      apply LinearMap.ext
      intro x
      rw [LinearMap.comp_apply,LinearMap.comp_apply,rightMul_apply,rightMul_apply,core_last,
        map_mul,counit_letter,mul_zero,zero_smul,LinearMap.zero_apply]
    rw [deconcat_snoc,deconcat_snoc,map_add,map_add,map_add,
      TensorProduct.map_tmul,TensorProduct.map_tmul,TensorProduct.map_tmul,
      core_one,TensorProduct.tmul_zero,zero_add,rightMul_apply,one_mul,cogenerator,
      LinearMap.id_apply,LinearMap.id_apply]
    have z : TensorProduct.map (LinearMap.id : Op k A) corestrict
        (cutR (letter a) (cutR (letter b) (deconcat v))) = 0 := by
      rw [cutR,cutR,← LinearMap.comp_apply (TensorProduct.map _ _) (TensorProduct.map _ _) (deconcat v),
        ← TensorProduct.map_comp,← LinearMap.comp_apply,← TensorProduct.map_comp,h,
        TensorProduct.map_zero_right,LinearMap.zero_apply]
    exact add_eq_left.mpr z

#print axioms cut_first
#print axioms cut_last
end HigherReconstruction.Characteristic.DiagonalBar
