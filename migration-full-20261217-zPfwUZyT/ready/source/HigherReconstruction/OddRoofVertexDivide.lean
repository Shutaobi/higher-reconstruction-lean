import HigherReconstruction.OddRoofVertexRows
/-! Exact divided Taylor coefficients, including the factor two
from the binary source bracket. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof

namespace PolyComparison.Flow
open Finset
open DiscChart
variable [CharZero k] {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

namespace Vertex
variable {n i j : ℕ} {x : LP k I} {T : Series P W}

theorem factorial (k : Type) [Field k] [CharZero k] {i n : ℕ} (h : i ≤ n) :
    (n.factorial:k)⁻¹ * (n.choose i:k) =
      (i.factorial:k)⁻¹ * ((n-i).factorial:k)⁻¹ := by
  have e : (n.choose i:k) * (i.factorial:k) * ((n-i).factorial:k) = (n.factorial:k) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
  have nz (m : ℕ) : (m.factorial:k) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  apply mul_left_cancel₀ (nz n)
  rw [← mul_assoc,mul_inv_cancel₀ (nz n),one_mul,← e]
  calc
    _ = (n.choose i:k) * ((i.factorial:k) * (i.factorial:k)⁻¹) *
        (((n-i).factorial:k) * ((n-i).factorial:k)⁻¹) := by
          rw [mul_inv_cancel₀ (nz i),mul_inv_cancel₀ (nz (n-i)),mul_one,mul_one]
    _ = _ := by ring

def divRow (T : Series P W) (x : LP k I) (n : ℕ) :=
  (n.factorial:k)⁻¹ • plain T x n

def markedRow (T : Series P W) (o : Weight.Labels I) (x : LP k I) (n : ℕ) :=
  (n.factorial:k)⁻¹ • T.U ((2,(2:k)⁻¹ • Weight.br o 1 1 x x)::List.replicate n (1,x))

def binary (P : Palette k I) := bracketL (Unfold.wt false P.g) 1 1 (k:=k)

omit [CharZero k] in
theorem binary_apply (a b : Arrays P) :
    binary P a b = br P .even 1 1 a b := bracketL_eval _ _ _ _ _

theorem weighted_pair (T : Series P W) (x : LP k I) (h : i ≤ n) :
    (n.factorial:k)⁻¹ • (n.choose i:k) •
      br P .even 1 1 (plain T x i) (plain T x (n-i)) =
    binary P (divRow T x i) (divRow T x (n-i)) := by
  rw [smul_smul,factorial k h,← binary_apply,divRow,divRow,
    map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm]

omit [CharZero k] in
theorem scale_source (T : Series P W) (o : Weight.Labels I)
    (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    T.U ((2,(2:k)⁻¹ • Weight.br o 1 1 x x)::List.replicate n (1,x)) =
      (2:k)⁻¹ • withPair T o x n := by
  obtain ⟨L,hL⟩ := T.slot [] (List.replicate n (1,x)) 2
  have m : Weight.br o 1 1 x x ∈ Weight.Pos k I W 2 :=
    Weight.space_mono (by omega : (1:ℤ) ≤ 1+1) (Weight.bracket_space o hx hx)
  simp only [List.nil_append] at hL
  rw [withPair,← hL _ (Submodule.smul_mem _ _ m),← hL _ m,map_smul]

theorem weighted_source (T : Series P W) (o : Weight.Labels I)
    (hx : x ∈ Weight.Pos k I W 1) (n : ℕ) :
    (n.factorial:k)⁻¹ • (n.choose 2:k) • withPair T o x (n-2) =
      if 2 ≤ n then markedRow T o x (n-2) else 0 := by
  by_cases h : 2 ≤ n
  · rw [if_pos h,smul_smul,factorial k h,markedRow,scale_source T o hx,
      show (Nat.factorial 2:k)=2 by norm_num [Nat.factorial],mul_comm,smul_smul]
  rw [if_neg h,Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero,zero_smul,smul_zero]

#print axioms factorial
#print axioms binary_apply
#print axioms weighted_pair
#print axioms scale_source
#print axioms weighted_source
end Vertex
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
