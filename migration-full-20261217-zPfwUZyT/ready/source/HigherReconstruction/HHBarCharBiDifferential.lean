import HigherReconstruction.HHBarCharLastCut

/-!
The unreduced two-sided bar over a strict dg algebra.
A cell [a|w|b] has both outer letters suspended.  Removing the
two suspensions shifts word degree by 2.  Its differential is
−b followed by removal of the length-one part.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

def bd : Op k A := letter.comp D.project - D.b

def aug : V k A →ₗ[k] L k A := -(θ g 1).comp D.project

theorem bd_apply (v : V k A) : bd D v = letter (D.project v) - D.b v := rfl

theorem proj_cell (a b : L k A) (w : V k A) :
    D.project (letter a * w * letter b) =
      -(counit k A w • D.mul (θ g 1 a) b) := by
  induction w using by_first with
  | zero => simp
  | add u v h j =>
    simp only [mul_add,add_mul,map_add,h,j,add_smul,neg_add]
  | smul r i h => simp only [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_neg,smul_eq_mul,mul_smul]
  | empty =>
    have h (i j : A) : D.project (word [i,j]) = koszulSign k (g i) •
        D.mul (letter₀ k i) (letter₀ k j) := D.project_word [i,j]
    rw [mul_one,map_one,one_smul,signed_binary D.project g D.mul h,
      theta_one,map_neg,LinearMap.neg_apply,neg_neg]
  | cons x y =>
    rw [D.project_long,map_mul,counit_letter,zero_mul,zero_smul,neg_zero]
    exact atLeast_mul (atLeast_mul (atLeast_letter _) (atLeast_mul (atLeast_letter _)
      (atLeast_zero y))) (atLeast_letter _)

theorem aug_cell (a b : L k A) (w : V k A) :
    aug D (letter a * w * letter b) = counit k A w • D.mul a (θ g 1 b) := by
  rw [aug,LinearMap.neg_apply,LinearMap.comp_apply,proj_cell,map_neg,neg_neg,map_smul,
    theta_mul,theta_twice]

theorem bd_cell (a b : L k A) (w : V k A) :
    bd D (letter a * w * letter b) =
      letter (D.d a) * w * letter b + left D (θ g 1 a) w * letter b +
      letter (θ g 1 a) * D.b w * letter b -
      letter (θ g 1 a) * parity g w * letter (D.d b) +
      letter (θ g 1 a) * right D b (parity g w) := by
  rw [bd_apply,proj_cell,map_neg,map_smul,mul_assoc,b_first,b_last,left_last]
  simp only [mul_assoc,mul_add,mul_sub]
  abel

theorem on_letter (x : L k A) : D.b (letter x) = -letter (D.d x) := by
  rw [← mul_one (letter x),b_first,left_one,D.b_zero,mul_zero,mul_one,sub_zero,sub_zero]

theorem bd_letter (x : L k A) : bd D (letter x) = 0 := by
  rw [bd_apply,D.project_letter,map_neg,on_letter,sub_self]

theorem bd_sq (v : V k A) : bd D (bd D v) = 0 := by
  have e : D.b (D.b v) = 0 := LinearMap.congr_fun D.square v
  rw [bd_apply D v,map_sub,bd_letter,bd_apply,RawDG.project,LinearMap.comp_apply,e,
    map_zero,map_zero,sub_zero,sub_zero]

theorem aug_d (v : V k A) : aug D (bd D v) = D.d (aug D v) := by
  have e : D.project (D.b v) = 0 :=
    (congrArg corestrict (show D.b (D.b v) = 0 from LinearMap.congr_fun D.square v)).trans
      (map_zero _)
  rw [aug,LinearMap.neg_apply,LinearMap.comp_apply,bd_apply,map_sub,e,D.project_letter,
    sub_zero,map_neg,neg_neg,theta_d,sign_one,neg_one_smul,LinearMap.neg_apply,
    LinearMap.comp_apply,map_neg]

theorem bd_long (v : V k A) : bd D v ∈ AtLeast k A 2 := by
  let F : Op k A := (LinearMap.id - letter.comp corestrict) -
    (counit k A).toLinearMap.smulRight (1 : V k A)
  have h : F (D.b v) ∈ AtLeast k A 2 := by
    apply map_mem_of_single
    intro i _
    change F (word (FreeMonoid.toList i)) ∈ AtLeast k A 2
    generalize FreeMonoid.toList i = l
    simp only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,
      LinearMap.smulRight_apply,AlgHom.toLinearMap_apply,corestrict_word,counit_word]
    cases l with
    | nil => simp [word_nil]
    | cons a w =>
      cases w with
      | nil => simp
      | cons b w =>
        simp only [map_zero,sub_zero,zero_smul]
        exact supported_word (by simp)
  simp only [F,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,LinearMap.smulRight_apply,
    AlgHom.toLinearMap_apply,D.form.counit_zero,zero_smul,sub_zero] at h
  rw [bd_apply,← neg_sub]
  exact Submodule.neg_mem _ h

#print axioms bd_cell
#print axioms bd_sq
#print axioms aug_d
#print axioms bd_long
end HigherReconstruction.Characteristic.DiagonalBar
