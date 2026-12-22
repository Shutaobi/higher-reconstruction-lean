import HigherReconstruction.OddRoofCFSlot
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
variable {P : Palette k I} {o : Weight.Labels I} {W : ℕ}

open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open Weight (Key wt)
namespace Grid
open scoped Classical
variable {p q r s : ℤ} {x : LP k I} {u v : Word k I}
variable {js ks : List (Key I)} {j : Key I}

namespace CFSource

open HigherReconstruction.ContactFormal HigherReconstruction.ContactFormal.Series
open Weight (Labels eta theta aboveCount belowCount χ wedgeL blade contractL dL Grade Colour)

variable {i j t : Key I} {X Y : LP k I} 

namespace Relabel
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ExteriorFiniteBasis
open HigherReconstruction.FormalSeriesPartial
open Weight.CellLink (joint joint_eq joint_total joint_total_support)
open HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle (aerialInput)
set_option synthInstance.maxHeartbeats 180000

variable {a : Option I → ℕ} {d : ℤ} {v : Exterior k I}


theorem spent_succ (a : Option I → ℕ) (i : I) (h : 0 < a (some i)) :
    power (spend a (some i)) + bump i = power a := by
  ext j
  rw [Finsupp.add_apply,power_at,power_at,spend]
  by_cases e : j = i
  · subst j
    rw [if_pos rfl,bump_here,Nat.sub_add_cancel h]
  rw [if_neg (fun x => e (Option.some.inj x)),bump_other e,add_zero]

theorem differentiate (k : Type) [Field k] (a : Option I → ℕ) (i : I) :
    coordDeriv (R:=k) i (MvPowerSeries.monomial (power a) (1:k)) =
      (a (some i):k) • MvPowerSeries.monomial (power (spend a (some i))) (1:k) := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_partial,MvPowerSeries.coeff_monomial,map_smul,
    MvPowerSeries.coeff_monomial,smul_eq_mul]
  by_cases h : m+bump i = power a
  · have t := congrArg (fun e : I →₀ ℕ => e i) h
    dsimp only at t
    rw [Finsupp.add_apply,bump_here,power_at] at t
    have e : m = power (spend a (some i)) :=
      add_right_cancel (h.trans (spent_succ a i (by omega)).symm)
    rw [if_pos h,if_pos e,t]
  rw [if_neg h,mul_zero]
  by_cases e : m = power (spend a (some i))
  · have z : a (some i) = 0 := by
      by_contra hn
      exact h (e ▸ spent_succ a i (by omega))
    rw [z,Nat.cast_zero,zero_mul]
  rw [if_neg e,mul_zero]

theorem dx_coefficient (k : Type) [Field k] (a : Option I → ℕ) (i : I)
    (b : ℤ × Finset I) :
    dL (some i) (coefficient k a b) =
      (a (some i):k) • coefficient k (spend a (some i)) b := by
  rw [coefficient,coefficient,Control.d_blade,applyCoordinate,dx_mon,differentiate,
    ← Weight.blade_scale]
  apply congrArg (blade _)
  exact map_smul (Finsupp.lsingle b.1 : MvPowerSeries I k →ₗ[k] La k I) _ _

omit [Fintype I] in
theorem dx_attach (o : Labels I) (n : ℕ) (i : I) (x : LP k I) :
    dL (some i) (attach k o n x) = attach k o n (dL (some i) x) := by
  have h : dL (some i) (η k I) = 0 := by
    rw [η,← up_zero,Control.d_pure]
  rw [attach]
  split
  · rfl
  rw [LinearMap.flip_apply,LinearMap.flip_apply,Weight.d_wedge,h,
    Weight.wedge_zero,add_zero]

variable [CharZero k]

theorem dual_theta (o : Labels I) (a : Option I → ℕ) (i : I) (x : Exterior k I) :
    dual o (some i) (slot o a x) =
      (a (some i):k) • slot o (spend a (some i)) x := by
  suffices (dual (k:=k) o (some i)).comp (slot o a) =
      (a (some i):k) • slot o (spend a (some i)) from LinearMap.congr_fun this x
  apply (joint o k).ext
  intro b
  rw [LinearMap.comp_apply,slot_joint,LinearMap.smul_apply,slot_joint,dual,dx_attach,
    dx_coefficient,map_smul,show spend a (some i) none = a none from if_neg (by simp)]

#print axioms spent_succ
#print axioms differentiate
#print axioms dx_coefficient
#print axioms dx_attach
#print axioms dual_theta
end Relabel
end CFSource
end Grid
end PolyComparison.Flow
end LaurentRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
