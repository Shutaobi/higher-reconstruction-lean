import HigherReconstruction.OddRoofLabels

/-! The path prism itself. A word determines its end state, its rewritten
even word and a sum over all possible places to insert the intervening
unit. The input and the array of words are completely unrestricted. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I] [CharZero k]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open scoped TensorProduct
variable (P : Palette k I)

variable {T : Type*}

def lastState : Bool → List (T × ℤ) → Bool
  | i,[] => i
  | i,a::w => lastState (first i a) w

def labels : Bool → List (T × ℤ) → List (T × ℤ)
  | _,[] => []
  | i,a::w => moveLabel i a :: labels (first i a) w

def framed : Bool → List (E P) → W P
  | _,[] => 1
  | i,a::w => letter (Y P i (first i a) (atom P a)) * framed (first i a) w

def arc : Bool → List (E P) → W P
  | i,[] => letter (q P i)
  | i,a::w => letter (q P i) * word (a::w) +
      letter (Y P i (first i a) (atom P a)) * arc (first i a) w

def U (i : Bool) : Module.End k (W P) :=
  Finsupp.linearCombination k fun t => arc P i (FreeMonoid.toList t)

theorem U_word (i : Bool) (w : List (E P)) : U P i (word w) = arc P i w := by
  let f : FreeMonoid (E P) → W P := fun t => arc P i (FreeMonoid.toList t)
  exact (Finsupp.linearCombination_single (v:=f) k 1 (FreeMonoid.ofList w)).trans (one_smul _ _)

theorem U_one (i : Bool) : U P i 1 = letter (q P i) := by rw [← word_nil,U_word,arc]

theorem U_cons (i : Bool) (a : E P) (w : List (E P)) : U P i (word (a::w)) =
    letter (q P i) * word (a::w) +
    letter (Y P i (first i a) (atom P a)) * U P (first i a) (word w) := by
  rw [U_word,arc,U_word]

def tailMap (i : Bool) : Module.End k (W P) :=
  U P i - LinearMap.mul k _ (letter (q P i))

theorem tail_eq (i : Bool) (v : W P) :
    tailMap P i v = U P i v - letter (q P i)*v := rfl

theorem split (i : Bool) (v : W P) :
    U P i v = letter (q P i)*v + tailMap P i v := by
  rw [tail_eq]; abel

theorem tail_one (i : Bool) : tailMap P i 1 = 0 := by
  rw [tail_eq,U_one,mul_one,sub_self]

theorem tail_cons (i : Bool) (a : E P) (v : W P) :
    tailMap P i (basis P a * v) =
      letter (Y P i (first i a) (atom P a)) * U P (first i a) v := by
  induction v using word_ind with
  | zero => simp
  | add v w h j => rw [mul_add,map_add,h,j,map_add,mul_add]
  | smul r w h => rw [mul_smul_comm,map_smul,h,map_smul,mul_smul_comm]
  | basis w => rw [tail_eq,← basis_cons,U_cons,add_sub_cancel_left]

theorem U_cons_linear (i : Bool) (a : E P) (v : W P) :
    U P i (basis P a * v) = letter (q P i) * (basis P a * v) +
      letter (Y P i (first i a) (atom P a)) * U P (first i a) v := by
  rw [split P i,tail_cons]

theorem tail_homogeneous (i j : Bool) (x : A P) (hx : ∀ a ∈ x.support, first i a = j)
    (v : W P) : tailMap P i (letter x * v) = letter (Y P i j x) * U P j v := by
  have e : x = ∑ a ∈ x.support, x a • atom P a := by
    have s : ∀ a, x a • atom P a = Finsupp.single a (x a) := by
      intro a
      rw [atom,letter₀,Finsupp.smul_single,smul_eq_mul,mul_one]
    simp only [s]
    exact (Finsupp.sum_single x).symm
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  rw [map_sum,Finset.sum_mul,map_sum,map_sum,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a h
  rw [map_smul,smul_mul_assoc,map_smul,map_smul,map_smul,smul_mul_assoc]
  change _ • tailMap P i (basis P a * v) = _
  rw [tail_cons,hx a h]

theorem tail_theta (i : Bool) (a : E P) (v : W P) :
    tailMap P i (letter (θ (gr P) 1 (atom P a)) * v) =
      letter (Y P i (first i a) (θ (gr P) 1 (atom P a))) * U P (first i a) v := by
  apply tail_homogeneous
  intro b hb
  rw [atom,theta_grade _ (atom_grade _ _)] at hb
  have e := Finsupp.support_smul hb
  by_cases h : a = b
  · rw [h]
  · exact False.elim ((Finsupp.mem_support_iff.mp e) (Finsupp.single_eq_of_ne (Ne.symm h)))

theorem tail_product (i : Bool) (a b : E P) (v : W P) :
    tailMap P i (letter ((d P).mul (θ (gr P) 1 (atom P a)) (atom P b)) * v) =
      letter (Y P i (first (first i a) b)
        ((d P).mul (θ (gr P) 1 (atom P a)) (atom P b))) * U P (first (first i a) b) v := by
  apply tail_homogeneous
  intro c hc
  have ha : Grade (gr P) (gr P a) (atom P a) := atom_grade _ _
  rw [theta_grade _ ha,map_smul,LinearMap.smul_apply] at hc
  exact step_product P i (Finsupp.support_smul hc)

#print axioms tail_homogeneous
#print axioms tail_theta
#print axioms tail_product
end Prism
end Taylor
end HigherReconstruction.OddRoof
