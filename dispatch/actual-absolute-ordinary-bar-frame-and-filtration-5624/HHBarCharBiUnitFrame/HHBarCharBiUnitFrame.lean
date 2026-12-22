import HigherReconstruction.HHBarCharBiRead
import HigherReconstruction.HHBarCharBiGrade

/-! On the actual unnormalized two-sided bar, restriction to the unit
at *both* outside positions inverts extension from middle words.
The converse only asserts equality on the original length ≥ 2 space. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {D : RawDG k g}

def unitFrame (E : StrictUnit D) : Op k A :=
  (BarMarked.rightMul (letter E.e)).comp (BarMarked.leftMul (letter E.e))

theorem unitFrame_apply (E : StrictUnit D) (w : V k A) :
    unitFrame E w = letter E.e * w * letter E.e := rfl

theorem unitFrame_long (E : StrictUnit D) (w : V k A) :
    unitFrame E w ∈ AtLeast k A 2 := by
  rw [unitFrame_apply]
  exact atLeast_mul (atLeast_mul (atLeast_letter _) (atLeast_zero _)) (atLeast_letter _)

theorem unitFrame_grade (E : StrictUnit D) {q : ℤ} {w : V k A}
    (hw : w ∈ Homogeneous k g q) : unitFrame E w ∈ piece k g q := by
  refine ⟨unitFrame_long E w,?_⟩
  rw [unitFrame_apply]
  change letter E.e * w * letter E.e ∈ Homogeneous k g (q-2)
  rw [show q-2=-1+q+(-1) by omega]
  exact grade_mul (grade_mul (letter_grade E.grade) hw) (letter_grade E.grade)

def readMiddle (E : StrictUnit D) (f : Co k A) : Co k A := f.comp (unitFrame E)

theorem readMiddle_evaluate (E : StrictUnit D) (n : ℤ) (f : Co k A) :
    readMiddle E (evaluate D n f) = f := by
  apply LinearMap.ext
  intro w
  rw [readMiddle,LinearMap.comp_apply,unitFrame_apply,eval_cell,E.theta,E.theta,
    E.leftUnit,E.rightUnit]

private theorem left_unitFrame (E : StrictUnit D) (a : L k A) (w : V k A) :
    left D a (unitFrame E w) = letter a * w * letter E.e := by
  rw [unitFrame_apply,mul_assoc,left_apply,E.rightUnit,← mul_assoc]

private theorem right_left_unitFrame (E : StrictUnit D) (a b : L k A) (w : V k A) :
    right D b (left D a (unitFrame E w)) = letter a * w * letter b := by
  rw [left_unitFrame,right_apply,E.leftUnit]

theorem evaluate_readMiddle (E : StrictUnit D) (n : ℤ) (f : Co k A)
    (hf : Compatible D n f) {v : V k A} (hv : v ∈ AtLeast k A 2) :
    evaluate D n (readMiddle E f) v = f v := by
  apply on_cells (P:=fun w => evaluate D n (readMiddle E f) w = f w) v hv
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv]
  · intro r w hw
    simp only [map_smul,hw]
  · intro a w b
    have hm : left D a (unitFrame E w) ∈ AtLeast k A 2 := by
      rw [left_unitFrame]
      exact atLeast_mul (atLeast_mul (atLeast_letter _) (atLeast_zero _)) (atLeast_letter _)
    have hL := (hf a (unitFrame E w) (unitFrame_long E w)).1
    have hR := (hf (θ g 1 b) (left D a (unitFrame E w)) hm).2
    rw [theta_twice,right_left_unitFrame,hL] at hR
    rw [eval_cell]
    change D.mul (θ g n a) (D.mul (f (unitFrame E w)) (θ g 1 b)) = _
    rw [hR,D.assoc]

#print axioms unitFrame_long
#print axioms unitFrame_grade
#print axioms readMiddle_evaluate
#print axioms evaluate_readMiddle
end HigherReconstruction.Characteristic.DiagonalBar
