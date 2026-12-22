import HigherReconstruction.D5GeoHyperplane

/-!
# Eliminating one coordinate in a complete local ring

First divide by the parameter t. The proof of divisibility uses
the actual coefficient formula for an infinite substitution.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Surface
open Singular Chart
open MvPowerSeries (X C monomial)
local notation "χ" => (X Axis.x : Ring3 K)
local notation "υ" => (X Axis.u : Ring3 K)
local notation "ζ" => (X Axis.z : Ring3 K)

local notation "𝔞" => vars K
local notation "𝕁" => jac (surf : Ring3 K)
local notation "𝕋" => (X V.t : S K)
local notation "𝕐" => (X V.y : S K)
local notation "ℤz" => (X V.z : S K)
local notation "𝕏" => (X V.x : S K)

omit [CharZero K]
open MvPowerSeries (HasSubst substAlgHom constantCoeff)

def inclusion : Axis → S K
 | .x => 𝕏
 | .u => 𝕐
 | .z => ℤz

theorem inc_subst : HasSubst (inclusion (K:=K)) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro i; cases i <;> simp [inclusion]

def inc : Ring3 K →ₐ[K] S K := substAlgHom inc_subst

theorem inc_X (i : Axis) : inc (X i : Ring3 K) = inclusion i :=
  MvPowerSeries.substAlgHom_X inc_subst i

theorem cut_inc (a b d : K) (f : Ring3 K) : cut a b d (inc f) = f := by
  apply Chart.composed_id inc_subst (hyper_subst a b d)
  intro i
  change cut a b d (inclusion i) = X i
  cases i <;> simp [inclusion,cut_X,hyper]

def zeroT (i : V) : S K := inc (hyper (0:K) 0 0 i)

theorem zeroT_subst : HasSubst (zeroT (K:=K)) :=
  (hyper_subst 0 0 0).comp inc_subst

theorem zeroT_at (i : V) : zeroT i = if i = V.t then 0 else (X i : S K) := by
  cases i <;> simp [zeroT,hyper,inc_X,inclusion]

theorem zeroT_term (e : Exp) (he : e V.t = 0) :
    (e.prod (fun s n => (zeroT s : S K)^n)) = monomial e 1 := by
  rw [MvPowerSeries.monomial_one_eq]
  apply Finsupp.prod_congr
  intro i hi
  have hn : i ≠ V.t := by rintro rfl; exact (Finsupp.mem_support_iff.mp hi) he
  rw [zeroT_at,if_neg hn]

theorem zeroT_kill (e : Exp) (he : e V.t ≠ 0) :
    (e.prod (fun s n => (zeroT s : S K)^n)) = 0 := by
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he)
  change (zeroT V.t : S K)^(e V.t) = 0
  rw [zeroT_at,if_pos rfl,zero_pow he]

theorem project_coeff (f : S K) (m : Exp) (hm : m V.t = 0) :
    MvPowerSeries.coeff m (inc (cut 0 0 0 f)) = MvPowerSeries.coeff m f := by
  have e : inc (cut 0 0 0 f) = substAlgHom (R:=K) zeroT_subst f :=
    Chart.composed (hyper_subst 0 0 0) inc_subst zeroT_subst (fun _ => rfl) f
  rw [e,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst zeroT_subst]
  rw [finsum_eq_single _ m]
  · rw [zeroT_term m hm,MvPowerSeries.coeff_monomial_same]
    simp
  · intro d hd
    by_cases h : d V.t = 0
    · rw [zeroT_term d h,MvPowerSeries.coeff_monomial_ne (Ne.symm hd),smul_zero]
    · rw [zeroT_kill d h,map_zero,smul_zero]

theorem parameter_division (f : S K) : 𝕋 ∣ f - inc (cut 0 0 0 f) := by
  apply MvPowerSeries.X_dvd_iff.mpr
  intro m hm
  rw [map_sub,project_coeff f m hm,sub_self]

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
