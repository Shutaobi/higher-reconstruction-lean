import HigherReconstruction.D5GeoCoordinates
import Mathlib.RingTheory.MvPowerSeries.Order

/-!
# §8 general section: actual coefficient gradient and order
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

omit [CharZero K]
open MvPowerSeries (X_pow_eq monomial_mul_monomial)
open Finsupp (single)

def surf : Ring3 K := χ^2 + υ*ζ^2 + υ^4

def diff (i : Axis) (f : Ring3 K) : Ring3 K :=
  fun n => ((n i + 1 : ℕ) : K) * MvPowerSeries.coeff (n + single i 1) f

theorem diff_coeff (i : Axis) (f : Ring3 K) (n : Axis →₀ ℕ) :
    MvPowerSeries.coeff n (diff i f) =
      ((n i + 1 : ℕ) : K) * MvPowerSeries.coeff (n + single i 1) f := rfl

theorem diff_add (i : Axis) (f g : Ring3 K) :
    diff i (f+g) = diff i f + diff i g := by
  ext n
  rw [diff_coeff,map_add,map_add,diff_coeff,diff_coeff,mul_add]

theorem diff_mon (i : Axis) (m : Axis →₀ ℕ) (a : K) :
    diff i (monomial m a) =
      if single i 1 ≤ m then monomial (m - single i 1) ((m i : K) * a) else 0 := by
  ext n
  rw [diff_coeff,MvPowerSeries.coeff_monomial]
  by_cases hm : single i 1 ≤ m
  · simp only [if_pos hm,MvPowerSeries.coeff_monomial,eq_tsub_iff_add_eq_of_le hm]
    split
    · next he => subst m; simp [Finsupp.add_apply]
    · simp
  · have hne : n + single i 1 ≠ m := by
      rintro rfl; exact hm le_add_self
    rw [if_neg hm,if_neg hne,mul_zero,map_zero]

def yz : Axis →₀ ℕ := single Axis.u 1 + single Axis.z 2

theorem yz_mon : υ * ζ^2 = monomial yz 1 := by
  rw [X_pow_eq,MvPowerSeries.X,monomial_mul_monomial,one_mul,yz]

theorem scalar_mon (m : Axis →₀ ℕ) (a : K) :
    C a * monomial m 1 = monomial m a := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply,monomial_mul_monomial,zero_add,mul_one]

theorem dx : diff Axis.x surf = 2 * χ := by
  have h : single Axis.x (2:ℕ) - single Axis.x 1 = single Axis.x 1 := by
    apply Finsupp.ext; intro i; cases i <;> simp
  rw [surf,yz_mon,X_pow_eq,X_pow_eq,diff_add,diff_add,diff_mon,diff_mon,diff_mon,
    show (2 : Ring3 K) = C (2:K) from (map_ofNat _ _).symm,MvPowerSeries.X,scalar_mon]
  norm_num [Finsupp.single_le_iff,Finsupp.single_apply,show Axis.u ≠ Axis.x by decide,show Axis.z ≠ Axis.x by decide,yz,h]

theorem du : diff Axis.u surf = ζ^2 + 4 * υ^3 := by
  have h : single Axis.u (4:ℕ) - single Axis.u 1 = single Axis.u 3 := by
    apply Finsupp.ext; intro i; cases i <;> simp
  rw [surf,yz_mon,X_pow_eq,X_pow_eq,diff_add,diff_add,diff_mon,diff_mon,diff_mon,
    X_pow_eq,X_pow_eq,show (4 : Ring3 K) = C (4:K) from (map_ofNat _ _).symm,scalar_mon]
  norm_num [Finsupp.single_le_iff,Finsupp.single_apply,show Axis.x ≠ Axis.u by decide,show Axis.z ≠ Axis.u by decide,yz,h]

theorem dz : diff Axis.z surf = 2 * (υ*ζ) := by
  have h : yz - single Axis.z 1 = single Axis.u 1 + single Axis.z 1 := by
    apply Finsupp.ext; intro i; cases i <;> simp [yz]
  rw [surf,yz_mon,X_pow_eq,X_pow_eq,diff_add,diff_add,diff_mon,diff_mon,diff_mon,
    show (2 : Ring3 K) = C (2:K) from (map_ofNat _ _).symm,MvPowerSeries.X,MvPowerSeries.X,
    monomial_mul_monomial,one_mul,scalar_mon]
  rw [h]
  norm_num [Finsupp.single_le_iff,Finsupp.single_apply,show Axis.x ≠ Axis.z by decide,show Axis.u ≠ Axis.z by decide,yz]

theorem order_two : (surf : Ring3 K).order = 2 := by
  have hx : (χ^2).order = 2 := by
    rw [X_pow_eq,MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,Finsupp.degree_single]
    norm_num
  have hz : (υ*ζ^2).order = 3 := by
    rw [yz_mon,MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,yz,Finsupp.degree_add,
      Finsupp.degree_single,Finsupp.degree_single]
    norm_num
  have hu : (υ^4).order = 4 := by
    rw [X_pow_eq,MvPowerSeries.order_monomial_of_ne_zero one_ne_zero,Finsupp.degree_single]
    norm_num
  have h : (χ^2 + υ*ζ^2).order = 2 := by
    rw [MvPowerSeries.order_add_of_order_ne (by rw [hx,hz]; norm_num),hx,hz,inf_eq_left.mpr]
    norm_num
  rw [surf,MvPowerSeries.order_add_of_order_ne (by rw [h,hu]; norm_num),h,hu,inf_eq_left.mpr]
  norm_num

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
