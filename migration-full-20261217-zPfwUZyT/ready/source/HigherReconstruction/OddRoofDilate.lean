import HigherReconstruction.OddRoofCoordinates
/-! Weighting of the finite Taylor coefficient after inverse output
scaling. The exponent is an integer Laurent exponent, not a half-power
of a chosen square root. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LaurentRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]
variable (L : Unary.Strict (evenWeights k I) (evenWeights k J))

section Character
omit [CharZero k]
variable {T : Type*} (g : T → ℤ)

def exponent (n : ℤ) (b : T) := (n-g b)/2

def dilate (n : ℤ) (c : kˣ) : Module.End k (Letters k T) :=
  Finsupp.linearCombination k (fun b => Finsupp.single b (c^(exponent g n b)).val)

theorem dilate_single (n : ℤ) (c : kˣ) (b : T) (r : k) :
    dilate g n c (Finsupp.single b r) = (c^(exponent g n b)).val • Finsupp.single b r := by
  rw [dilate,Finsupp.linearCombination_single,Finsupp.smul_single,
    Finsupp.smul_single,smul_eq_mul,smul_eq_mul,mul_comm]

theorem dilate_eval (n : ℤ) (c : kˣ) (x : Letters k T) (b : T) :
    dilate g n c x b = (c^(exponent g n b)).val * x b := by
  classical
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,Finsupp.add_apply,hx,hy,Finsupp.add_apply,mul_add]
  | single a r =>
    rw [dilate_single,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
    split
    · subst b;rfl
    · rw [mul_zero,mul_zero]

theorem cancel_chars (n j : ℤ) (c : kˣ) (x : Letters k T) :
    dilate g (n+2*j) c (dilate g n c⁻¹ x) = (c^j).val • x := by
  apply Finsupp.ext
  intro b
  have e : exponent g (n+2*j) b = j + exponent g n b := by unfold exponent;omega
  have h : c ^ exponent g (n+2*j) b * (c⁻¹) ^ exponent g n b = c^j := by
    rw [e,zpow_add,inv_zpow,mul_inv_cancel_right]
  rw [dilate_eval,dilate_eval,Finsupp.smul_apply,smul_eq_mul,← mul_assoc]
  exact congrArg (fun a : kˣ => a.val * x b) h

theorem move_dilate (n j : ℤ) (c : kˣ) (x : Letters k T)
    (h : ∀ b ∈ x.support, exponent g n b = j) :
    move false g n (dilate g n c x) = (c^j).val • place j x := by
  conv_lhs => rw [← Finsupp.sum_single x,map_finsuppSum,map_finsuppSum]
  conv_rhs => rw [← Finsupp.sum_single x,map_finsuppSum,Finsupp.sum,Finset.smul_sum]
  rw [Finsupp.sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [dilate_single,map_smul,move_single,h b hb,place_single]
  exact congrArg (fun i => (c^j).val • Finsupp.single (b,i) (x b)) (h b hb)

end Character
variable (P : Palette k I) (R : Palette k J)
theorem finite_degree (a : P.S) (b : R.S)
    (h : b ∈ (finiteLinear L P R (Finsupp.single a 1)).support) : R.g b = P.g a := by
  classical
  change b ∈ (forget (letters L P R (place 0 (Finsupp.single a 1)))).support at h
  rw [place_single,forget,Finsupp.lmapDomain_apply] at h
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
  exact (preserves L P R _ t ht).1

theorem move_letters (n : ℤ) (x : Letters k P.S) :
    letters L P R (move false P.g n x) =
      move false R.g n (dilate R.g n (evenScalar L) (finiteLinear L P R x)) := by
  have h (a : P.S) :
      letters L P R (move false P.g n (Finsupp.single a 1)) =
      move false R.g n (dilate R.g n (evenScalar L) (finiteLinear L P R (Finsupp.single a 1))) := by
    rw [move_single,← place_single,value,move_dilate R.g n (exponent P.g n a)]
    · rfl
    intro b hb
    rw [exponent,finite_degree L P R a b hb]
    rfl
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add,map_add]
  | single a r =>
    rw [show Finsupp.single a r = r • Finsupp.single a (1:k) by
      rw [Finsupp.smul_single,smul_eq_mul,mul_one],map_smul,map_smul,h,map_smul,map_smul,map_smul]

#print axioms dilate_eval
#print axioms cancel_chars
#print axioms move_dilate
#print axioms finite_degree
#print axioms move_letters
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
