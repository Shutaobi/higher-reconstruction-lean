import HigherReconstruction.HHBarCharDG

/-!
# Input for the signed suspension of a strict dg algebra

The data consist only of a homogeneous basis, differential and
multiplication laws. There is no bar identity among the hypotheses.
-/
noncomputable section
namespace HigherReconstruction.Characteristic
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} {p q r : ℤ}


/-- A graded dg algebra, not necessarily nonpositive.
Here g i denotes the degree of the suspended letter i. -/
structure RawDG (k : Type*) [Field k] (g : A → ℤ) where
  d : Letters k A →ₗ[k] Letters k A
  mul : Letters k A →ₗ[k] Letters k A →ₗ[k] Letters k A
  d_grade : ∀ i a, a ∈ (d (Finsupp.single i 1)).support → g a = g i+1
  mul_grade : ∀ i j a, a ∈ (mul (Finsupp.single i 1) (Finsupp.single j 1)).support →
    g a = g i + g j + 1
  sq : ∀ x, d (d x) = 0
  assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leibniz : ∀ i y, d (mul (Finsupp.single i 1) y) =
    mul (d (Finsupp.single i 1)) y + koszulSign k (g i+1) • mul (Finsupp.single i 1) (d y)

namespace RawDG
variable (D : RawDG k g)

def m : List A → Letters k A
  | [] => 0
  | [i] => -D.d (Finsupp.single i 1)
  | [i,j] => koszulSign k (g i) • D.mul (Finsupp.single i 1) (Finsupp.single j 1)
  | _::_::_::_ => 0

theorem higher (w : List A) (h : 3 ≤ w.length) : D.m w = 0 := by
  match w with
  | [] | [_] | [_,_] => simp at h
  | _::_::_::_ => rfl

theorem grade : ∀ w, ∀ a ∈ (D.m w).support, g a = degree g w + 1 := by
  intro w a ha
  match w with
  | [] | _::_::_::_ => simp [m] at ha
  | [i] =>
    rw [m,Finsupp.support_neg] at ha
    simpa [degree] using D.d_grade i a ha
  | [i,j] =>
    rw [m] at ha
    have h := Finsupp.support_smul ha
    simpa [degree] using D.mul_grade i j a h

def b : Op k A := insertionBar g D.m

theorem b_read : read D.b = D.m := by
  funext w
  change (corestrict.comp (insertionBar g D.m)) (word w) = _
  rw [BarNormalizedDefect.corestrict_insertion,taylor_word]
  cases w <;> rfl

theorem b_zero : D.b 1 = 0 := by
  rw [b,← word_nil,insertionBar_word]
  rfl

theorem form : Form g 1 D.b := by
  have h : Relative LinearMap.id (signOp g 1) D.b := by
    rw [signOp,show (fun a => 1 * g a) = g by funext a; rw [one_mul]]
    exact insertion_odd g D.m
  have eq : pack g 1 D.m = D.b := by
    apply Relative.ext (pack_relative _ _ _) h rfl (signOp_one _ _)
    apply ext_word
    intro w
    exact congrFun ((pack_read g 1 D.m).trans D.b_read.symm) w
  rw [← eq]
  exact pack_form D.grade

#print axioms form
#print axioms grade
#print axioms b_read
end RawDG
end HigherReconstruction.Characteristic
