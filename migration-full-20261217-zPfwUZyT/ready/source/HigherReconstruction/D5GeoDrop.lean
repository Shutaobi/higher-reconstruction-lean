import HigherReconstruction.D5GeoShift

/-!
# Coordinate evaluation on a formal disk

Division by an arbitrary individual variable in the four-dimensional
complete local ring, with the quotient evaluated inside the same domain.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Local
open Singular V Section
open MvPowerSeries (X C monomial HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

omit [CharZero K]
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)

variable (i : V)

def erase (j : V) : S K := if j = i then 0 else X j

theorem erase_subst : HasSubst (erase (K:=K) i) := by
  apply MvPowerSeries.hasSubst_of_constantCoeff_zero
  intro j; unfold erase; split <;> simp

def drop : S K →ₐ[K] S K := substAlgHom (erase_subst i)

theorem drop_X (j : V) : drop i (X j) = if j = i then 0 else (X j : S K) :=
  MvPowerSeries.substAlgHom_X (erase_subst i) j

theorem drop_axis (h : i ≠ t) (a : O K) : drop i (axis a) = axis a := by
  apply Chart.composed axisSubst (erase_subst i) axisSubst
  intro _
  exact (drop_X i t).trans (if_neg (Ne.symm h))

theorem kept (e : Exp) (he : e i = 0) :
    (e.prod (fun s n => (erase i s : S K)^n)) = monomial e 1 := by
  rw [MvPowerSeries.monomial_one_eq]
  apply Finsupp.prod_congr
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.mp hj) he
  rw [erase,if_neg hn]

theorem deleted (e : Exp) (he : e i ≠ 0) :
    (e.prod (fun s n => (erase i s : S K)^n)) = 0 := by
  apply Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr he)
  change (erase i i : S K)^(e i) = 0
  rw [erase,if_pos rfl,zero_pow he]

theorem drop_coeff (f : S K) (m : Exp) (hm : m i = 0) :
    MvPowerSeries.coeff m (drop i f) = MvPowerSeries.coeff m f := by
  rw [drop,MvPowerSeries.coe_substAlgHom,MvPowerSeries.coeff_subst (erase_subst i)]
  rw [finsum_eq_single _ m]
  · rw [kept i m hm,MvPowerSeries.coeff_monomial_same]; simp
  · intro d hd
    by_cases h : d i = 0
    · rw [kept i d h,MvPowerSeries.coeff_monomial_ne (Ne.symm hd),smul_zero]
    · rw [deleted i d h,map_zero,smul_zero]

theorem divide (f : S K) : X i ∣ f - drop i f := by
  apply MvPowerSeries.X_dvd_iff.mpr
  intro m hm
  rw [map_sub,drop_coeff i f m hm,sub_self]

variable (c : K)

def center : S K →ₐ[K] S K := substAlgHom (forward_subst c)

theorem center_X (j : V) : center c (X j) = forward c j :=
  MvPowerSeries.substAlgHom_X (forward_subst c) j

theorem center_axis (a : O K) : center c (axis a) = axis a :=
  Chart.composed axisSubst (forward_subst c) axisSubst
    (fun _ => by change center c 𝕋 = 𝕋; simp [center_X,forward,disp]) a

theorem center_y : center c (relY c) = 𝕐 := by
  rw [← backward_y,backward,map_sub,center_axis,center_X,forward,add_sub_cancel_right]
theorem center_z : center c (relZ c) = ℤz := by
  rw [← backward_z,backward,map_sub,center_axis,center_X,forward,add_sub_cancel_right]

theorem center_x : center c 𝕏 = 𝕏 := by
  simp [center_X,forward,disp,sectionVars]

theorem nonzero (i : V) : (X i : S K) ≠ 0 := by
  intro h
  have e := congrArg (MvPowerSeries.coeff (Finsupp.single i 1)) h
  rw [map_zero,MvPowerSeries.X,MvPowerSeries.coeff_monomial_same] at e
  exact one_ne_zero e

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
