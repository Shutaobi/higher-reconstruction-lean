import HigherReconstruction.HHBarCharBiCocycle
import HigherReconstruction.HHBarCharBiGrade
import HigherReconstruction.HHBarCharStrict
import HigherReconstruction.HHBarCharLowen

/-!
## Two-object polynomial paths

The leftmost vertex is the target. A list stores every successive
arrow and its source. On the tensor of suspended arrows a prefix
is signed by -θ₁ on each of its factors. The differential is
d + t [diag(W,0),-]. Products of composable arrows have no t-term.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}


structure Odd (D : RawDG k g) where
  x : L k A
  grade : Grade g 0 x
  closed : D.d x = 0
  central : ∀ a, D.mul x a = D.mul (θ g 1 a) x

namespace Odd
variable (W : Odd D)

theorem square [CharZero k] : D.mul W.x W.x = 0 := by
  have h := W.central W.x
  rw [theta_grade 1 W.grade,zero_add,one_mul,sign_one,neg_one_smul,map_neg,LinearMap.neg_apply] at h
  have e : (2:k) • D.mul W.x W.x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp e).resolve_left (by norm_num)

def cycle : D.bar.cycles 0 :=
  ⟨put g 0 W.x,(DG.strict_iff D.presentation _ _).mpr
    ⟨W.grade,W.closed,by
      intro i
      have h := W.central (letter₀ k i)
      rw [theta_grade _ (atom_grade g i),map_smul,LinearMap.smul_apply] at h
      exact h⟩⟩

def active (i : Bool) := if i then W.x else 0

def shear (i j : Bool) (a : L k A) :=
  D.mul (W.active i) a - D.mul (θ g 1 a) (W.active j)

theorem shear_same (i : Bool) (a : L k A) : W.shear i i a = 0 := by
  cases i
  · simp [shear,active]
  · simp [shear,active,W.central]

theorem shear_forward (a : L k A) : W.shear true false a = D.mul W.x a := by
  simp [shear,active]

theorem shear_backward (a : L k A) : W.shear false true a = -D.mul W.x a := by
  simp [shear,active,W.central]

end Odd

abbrev Path (k A : Type*) [Field k] := List (L k A × Bool)
abbrev Family (k A : Type*) [Field k] := Bool → List Bool → Co k A

def labels (w : Path k A) : List Bool := w.map Prod.snd
def tensor (w : Path k A) : V k A := (w.map (fun a => letter a.1)).prod
def ev (F : Family k A) (i : Bool) (w : Path k A) := F i (labels w) (tensor w)

def stop (i : Bool) : Path k A → Bool
  | [] => i
  | (_,j)::w => stop j w

theorem tensor_cons (a : L k A) (j : Bool) (w : Path k A) :
    tensor ((a,j)::w) = letter a * tensor w := rfl

theorem ev_zero (F : Family k A) (i : Bool) (w : Path k A) (h : tensor w = 0) :
    ev F i w = 0 := by rw [ev,h,map_zero]

def parityX (g : A → ℤ) (a : L k A) := -θ g 1 a

theorem parityX_grade {x : L k A} (h : Grade g p x) :
    parityX g x = koszulSign k p • x := by
  rw [parityX,theta_grade _ h,one_mul,← neg_sign,neg_smul,neg_neg]

/-- Internal bar faces, either constant term (s = false) or coefficient
of t (s = true). Taking the output function as an argument allows
vertex lists to change when an adjacent pair is multiplied. -/
def inside (W : Odd D) (s : Bool) (i : Bool) (F : Path k A → L k A) : Path k A → L k A
  | [] => 0
  | (a,j)::w =>
    -F (((if s then W.shear i j a else D.d a),j)::w) +
    (if s then 0 else match w with
      | [] => 0
      | (b,l)::v => F ((D.mul (parityX g a) b,l)::v)) +
    inside W s j (fun v => F ((parityX g a,j)::v)) w

def front (D : RawDG k g) (p : ℤ) (F : Family k A) : Path k A → L k A
  | [] => 0
  | (a,j)::w => D.mul (θ g (p+1) a) (ev F j w)

def back (D : RawDG k g) (F : Family k A) (i : Bool) : Path k A → L k A
  | [] => 0
  | a::w => D.mul (θ g 1 (ev F i (a::w).dropLast)) ((a::w).getLast (by simp)).1

#print axioms Odd.square
#print axioms Odd.cycle
#print axioms inside
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
