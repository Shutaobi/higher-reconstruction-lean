import HigherReconstruction.HHBarCharLength

/-!
# Derivation of the dg bar square from ordinary algebra laws

No division by two: the two mixed coproduct terms cancel directly.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


theorem Form.square {D : Op k A} (hd : Form g 1 D) : Form g (1+1) (D.comp D) := by
  constructor
  · intro w
    have h := hd.grade (hd.1 w)
    rw [add_assoc] at h
    exact h
  · have a : deconcat.comp D = (twice g 1 D).comp deconcat := hd.2
    have e : (twice g 1 D).comp (twice g 1 D) = twice g (1+1) (D.comp D) := by
      have s (X : Biwords k A →ₗ[k] Biwords k A) : koszulSign k 1 • X = -X := by
        rw [sign_one]
        exact neg_one_smul k X
      unfold twice
      simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,
        LinearMap.id_comp,LinearMap.comp_id,signOp_add,hd.sign 1,one_mul,
        TensorProduct.map_smul_left,s]
      abel
    change deconcat.comp (D.comp D) = (twice g (1+1) _).comp deconcat
    rw [← LinearMap.comp_assoc,a,LinearMap.comp_assoc,a,← LinearMap.comp_assoc,e]

namespace RawDG

variable (D : RawDG k g)

theorem sq_two (i j : A) : D.project (D.b (word [i,j])) = 0 := by
  rw [D.binary_word,map_add,map_add,D.project_letter,map_smul,D.project_back,
    D.project_front _ _ (g i+1) (by simpa [degree] using D.grade [i])]
  simp only [m,map_neg,LinearMap.neg_apply,map_smul,D.leibniz,← neg_sign,
    smul_neg,neg_smul,smul_add,smul_smul,sign_square,one_smul]
  abel

theorem sq_three (i j l : A) : D.project (D.b (word [i,j,l])) = 0 := by
  have h : ∀ a ∈ (D.m [i,j]).support, g a = g i + g j + 1 := by
    simpa [degree] using D.grade [i,j]
  rw [D.ternary_word,D.project_front _ _ _ h,D.project_back,m,m,map_smul,
    LinearMap.smul_apply,map_smul,D.assoc,← neg_sign,koszulSign_add,neg_smul,
    mul_smul,smul_comm (koszulSign k (g j)) (koszulSign k (g i)),neg_add_cancel]

theorem project_square (w : List A) : D.project (D.b (word w)) = 0 := by
  match w with
  | [] => rw [word_nil,D.b_zero,map_zero]
  | [i] => rw [D.unary_word,D.project_letter,m,map_neg,D.sq,neg_zero,neg_zero]
  | [i,j] => exact D.sq_two i j
  | [i,j,l] => exact D.sq_three i j l
  | _::_::_::_::_ => exact D.big_word _ (by simp)

theorem square : (insertionBar g D.m).comp (insertionBar g D.m) = 0 := by
  apply D.form.square.2.detect rfl (signOp_one _ _)
  apply ext_word
  intro w
  exact D.project_square w

def bar : AlgebraBar k g where
  b := D.b
  form := D.form
  uncurved := D.b_zero
  square := D.square

def presentation : DG D.bar where
  d := D.d
  mul := D.mul
  one i := D.project_word [i]
  two i j := D.project_word [i,j]
  higher w h := (D.project_word w).trans (D.higher w h)

#print axioms Form.square
#print axioms square
#print axioms bar
#print axioms presentation
end RawDG
end HigherReconstruction.Characteristic
