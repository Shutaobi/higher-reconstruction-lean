import HigherReconstruction.ContactHKRUnaryBar
import HigherReconstruction.ContactHKREulerLeibniz
import HigherReconstruction.OddRoofComplex

/-! The actual Euler coordinate is a normalized cycle in the even
algebraic Hochschild complex, with no relative-linear restriction. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
open HigherReconstruction.HHBarMap HigherReconstruction.BarDesuspension
open Finsupp
variable {k I : Type*} [Field k] [CharZero k] [Fintype I] [DecidableEq I]
variable (P : Palette k I)

def eulerArray : Co k (P.S × ℤ)
  | [z] => single z (z.2:k)
  | _ => 0

omit [CharZero k] in
theorem eulerArray_supported : Supported 1 (eulerArray P) := by
  intro w h
  cases w with
  | nil => rfl
  | cons x l => cases l with
    | nil => exact (h rfl).elim
    | cons y l => rfl

theorem mu_supported : Supported 2 (mu₀ P) := by
  intro w h
  match w with
  | [] | [_] | _::_::_::_ => rfl
  | [a,b] => exact (h rfl).elim

omit [CharZero k] in
theorem eulerArray_normal : norm (P.u,0) (eulerArray P) := by
  intro w h
  match w with
  | [] | _::_::_ => rfl
  | [a] =>
    have e : a = (P.u,0) := (List.mem_singleton.mp h).symm
    subst a
    simp [eulerArray]

omit [CharZero k] in
theorem eulerArray_grade : HigherReconstruction.Characteristic.ArrayGraded (wt false P.g) 0 (eulerArray P) := by
  intro w a h
  match w with
  | [] | _::_::_ => simp [eulerArray] at h
  | [b] =>
    have e : a = b := by
      by_contra ne
      exact Finsupp.mem_support_iff.mp h (Finsupp.single_eq_of_ne ne)
    subst a
    simp [HigherReconstruction.BarTriangular.degree]

theorem expWeight_basis_mul (a b : P.S × ℤ) :
    expWeight (P.basic.repr (P.basic a * P.basic b)) =
      ((a.2:k)+(b.2:k)) • P.basic.repr (P.basic a * P.basic b) := by
  rw [← euler_repr,euler_basis_mul,euler_basis,euler_basis,
    smul_mul_assoc,mul_smul_comm,← add_smul,map_smul]

omit [CharZero k] in
theorem eulerArray_linearCombination :
    Finsupp.linearCombination k (fun a => eulerArray P [a]) = expWeight := by
  apply Finsupp.lhom_ext
  intro a c
  rw [Finsupp.linearCombination_single,expWeight_single,eulerArray]
  simp only [Finsupp.smul_single,smul_eq_mul]
  rw [mul_comm]

theorem eulerArray_left (a b : P.S × ℤ) :
    brace (wt false P.g) (mu₀ P) [(0,eulerArray P)] [a,b] =
      ((a.2:k)+(b.2:k)) • mu₀ P [a,b] := by
  simp [brace,aux,allCuts,splits,eulerArray,sign_zero,Finsupp.linearCombination_single,add_smul]

theorem eulerArray_right (a b : P.S × ℤ) :
    brace (wt false P.g) (eulerArray P) [(1,mu₀ P)] [a,b] =
      ((a.2:k)+(b.2:k)) • mu₀ P [a,b] := by
  simp [brace,aux,allCuts,splits,mu₀,HigherReconstruction.BarTriangular.degree,sign_zero]
  rw [eulerArray_linearCombination,expWeight_basis_mul]
  exact smul_comm _ _ _

theorem eulerArray_closed : δ (dg₀ P) 0 (eulerArray P) = 0 := by
  rw [δ_eval,dg₀_m]
  funext w
  change differential _ _ _ _ _ = 0
  by_cases h : w.length = 2
  · match w with
    | [] | [_] | _::_::_::_ => simp at h
    | [a,b] =>
      simp only [differential,bracket,mul_zero,sign_zero,one_smul,Pi.sub_apply]
      rw [eulerArray_left,eulerArray_right,sub_self]
  · simp only [differential,bracket,mul_zero,sign_zero,one_smul,Pi.sub_apply]
    have h₁ : w.length + 1 ≠ 2 + 1 := by omega
    have h₂ : w.length + 1 ≠ 1 + 2 := by omega
    rw [one_brace_arity _ (mu_supported P) (eulerArray_supported P) 0 w h₁,
      one_brace_arity _ (eulerArray_supported P) (mu_supported P) 1 w h₂,sub_self]

#print axioms eulerArray_closed
end HigherReconstruction.ContactFormal.HKR
