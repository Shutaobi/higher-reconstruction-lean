import HigherReconstruction.OddRoofTrace

/-! Removing the constant binary operation before evaluating the MC
equation. Every statement includes the zero coefficient. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
  HigherReconstruction.Characteristic
variable {k A : Type*} [Field k] {g : A → ℤ} {p : ℤ}
set_option maxHeartbeats 900000

namespace Gauge
open Finset
variable {X U : Co k A}

def correction (D : RawDG k g) (X U : Co k A) : ℕ → Co k A
  | 0 => U-D.m
  | n+1 => Y g X U (n+1)

def dt (X : Co k A) : ℕ → Co k A
  | 0 => -X
  | _+1 => 0

theorem bracket_add (g : A → ℤ) (p q : ℤ) (a b c : Co k A) :
    bracket g p q (a+b) c = bracket g p q a c + bracket g p q b c := by
  rw [← bracketL_eval,map_add,LinearMap.add_apply,bracketL_eval,bracketL_eval]

theorem add_bracket (g : A → ℤ) (p q : ℤ) (a b c : Co k A) :
    bracket g p q a (b+c) = bracket g p q a b + bracket g p q a c := by
  rw [← bracketL_eval,map_add,bracketL_eval,bracketL_eval]

theorem reverse_zero (g : A → ℤ) (f h : Co k A) :
    bracket g 0 1 f h = bracket g 1 0 h (-f) := by
  rw [skew,zero_mul,sign_zero,one_smul,← bracketL_eval g 1 0 h (-f),map_neg,bracketL_eval]

theorem correction_pair (D : RawDG k g) (X U : Co k A) (i j : ℕ) :
    bracket g 1 1 (Y g X U i) (Y g X U j) =
      bracket g 1 1 (correction D X U i) (correction D X U j) +
        (if i=0 then δ D 1 (correction D X U j) else 0) +
        (if j=0 then δ D 1 (correction D X U i) else 0) := by
  have e : Y g X U 0 = D.m + correction D X U 0 := by rw [Y,correction,add_sub_cancel]
  cases i <;> cases j
  · rw [e,expanded]
    simp only [if_true,two_smul]
    abel
  · rw [e,bracket_add,δ_eval,differential]
    simp only [if_true,Nat.succ_ne_zero,if_false,add_zero]
    rw [add_comm];rfl
  · rw [e,add_bracket,δ_eval,differential,one_symmetric g _ D.m]
    simp only [if_true,Nat.succ_ne_zero,if_false,add_zero]
    rw [add_comm,δ_eval,differential];rfl
  · simp [correction]

variable [CharZero k]

theorem correction_curve (D : RawDG k g) (hX : ArrayGraded g 0 X) (hU : ArrayGraded g 1 U)
    (h : U [] = 0) (sq : (insertionBar g U).comp (insertionBar g U) = 0) (n : ℕ) :
    δ D 1 (correction D X U n) + (2:k)⁻¹ •
      (∑ i ∈ range (n+1), bracket g 1 1 (correction D X U i) (correction D X U (n-i))) = 0 := by
  have e := Y_square hX hU h sq n
  simp only [correction_pair D X U,sum_add_distrib] at e
  have l : (∑ i ∈ range (n+1), if i=0 then δ D 1 (correction D X U (n-i)) else 0) =
      δ D 1 (correction D X U n) := by simp
  have r : (∑ i ∈ range (n+1), if n-i=0 then δ D 1 (correction D X U i) else 0) =
      δ D 1 (correction D X U n) := by
    rw [sum_eq_single_of_mem n (by simp)]
    · simp
    · intro i hi hn
      rw [if_neg (by have := mem_range.mp hi;omega)]
  rw [l,r] at e
  apply (smul_right_injective _ (two_ne_zero (α:=k)))
  dsimp only
  rw [smul_zero]
  rw [smul_add,smul_inv_smul₀ two_ne_zero,two_smul]
  rw [← e]
  abel

theorem correction_motion (D : RawDG k g) (X U : Co k A) (n : ℕ) :
    ((n:k)+1) • correction D X U (n+1) =
      δ D 0 (dt X n) +
        ∑ i ∈ range (n+1), bracket g 1 0 (correction D X U i) (dt X (n-i)) := by
  rw [sum_eq_single_of_mem n (by simp)]
  · rw [Nat.sub_self,correction,Y_step,reverse_zero]
    cases n with
    | zero =>
      have t : Y g X U 0 = D.m + correction D X U 0 := by rw [Y,correction,add_sub_cancel]
      rw [t,bracket_add,dt,δ_eval,differential]
    | succ n =>
      rw [dt,dt,map_zero,zero_add,correction]
  · intro i hi hn
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (show n-i ≠ 0 by have := mem_range.mp hi;omega)
    rw [hb,dt,← bracketL_eval,map_zero]

#print axioms correction_pair
#print axioms correction_curve
#print axioms correction_motion
end Gauge
end HigherReconstruction.OddRoof.Taylor
