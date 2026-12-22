import HigherReconstruction.HHBarCharBiActions
import HigherReconstruction.HHBarCharBiContract
import HigherReconstruction.DiagonalTowerComplex

/-!
The two-sided bar complex, in cohomological grading. Its elements
are finite sums of words; no product completion occurs.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


open DiagonalTower
variable (D : RawDG k g)

def piece (k : Type*) [Field k] (g : A → ℤ) (n : ℤ) : Submodule k (V k A) :=
  AtLeast k A 2 ⊓ Homogeneous k g (n-2)

def bar : Cochain.{_,_} k where
  X := fun n => piece k g n
  d n := ((bd D).comp (piece k g n).subtype).codRestrict (piece k g (n+1)) (by
    intro v
    refine ⟨bd_long D v.val,?_⟩
    have h : D.b v.val ∈ Homogeneous k g (n+1-2) := by
      rw [show n+1-2 = n-2+1 by omega]
      exact D.form.grade v.property.2
    exact Submodule.sub_mem _ (letter_grade (from_word h)) h)
  dd _ v := Subtype.ext (bd_sq D v.val)

theorem graded_d {x : L k A} (h : Grade g p x) : Grade g (p+1) (D.d x) := by
  have f : D.b (letter x) ∈ Homogeneous k g (p+1) := D.form.grade (letter_grade h)
  rw [on_letter] at f
  have j := from_word f
  rw [map_neg,cogenerator] at j
  unfold Grade at j
  rwa [Finsupp.support_neg] at j

theorem graded_mul {x y : L k A} (hx : Grade g p x) (hy : Grade g q y) :
    Grade g (p+q+1) (D.mul x y) := by
  have f : D.b (letter x * letter y) ∈ Homogeneous k g (p+q+1) :=
    D.form.grade (grade_mul (letter_grade hx) (letter_grade hy))
  have h : Grade g (p+q+1) (D.project (letter x * letter y)) := from_word f
  rw [D.project_product x y p hx] at h
  intro i hi
  apply h i
  rw [show D.mul x y = koszulSign k p • (koszulSign k p • D.mul x y) by
    rw [smul_smul,sign_square,one_smul]] at hi
  exact Finsupp.support_smul hi

theorem theta_preserves {x : L k A} (a : ℤ) (hx : Grade g p x) : Grade g p (θ g a x) := by
  rw [theta_grade _ hx]
  exact fun i hi => hx i (Finsupp.support_smul hi)

theorem aug_grade {v : V k A} (hv : v ∈ piece k g p) :
    Grade g (p-1) (aug D v) := by
  have e : Grade g (p-1) (D.project v) := by
    rw [show p-1=p-2+1 by omega]
    exact from_word (D.form.grade hv.2)
  rw [aug,LinearMap.neg_apply,LinearMap.comp_apply]
  unfold Grade
  rw [Finsupp.support_neg]
  exact theta_preserves 1 e

theorem section_mem (E : StrictUnit D) {a : L k A} (h : Grade g (p-1) a) :
    E.sectionMap a ∈ piece k g p := by
  rw [E.section_apply]
  refine ⟨atLeast_mul (atLeast_letter _) (atLeast_letter _),?_⟩
  rw [show p-2 = -1+(p-1) by omega]
  exact grade_mul (letter_grade E.grade) (letter_grade (theta_preserves 1 h))

theorem contracting (E : StrictUnit D) {v : V k A} (hv : v ∈ piece k g p) :
    letter E.e * v ∈ piece k g (p-1) := by
  refine ⟨atLeast_mono (atLeast_mul (atLeast_letter _) hv.1) (by decide),?_⟩
  rw [show p-1-2 = -1 + (p-2) by omega]
  exact grade_mul (letter_grade E.grade) hv.2

#print axioms bar
#print axioms aug_grade
#print axioms section_mem
end HigherReconstruction.Characteristic.DiagonalBar
