import HigherReconstruction.D5LowY

/-!
# Vanishing of the two partials of the square factor

We work at every prime of the complete local family, using arbitrary
maps to integral domains. Over t ≠ 0 this forces the repeated root;
over t = 0 it will force the origin.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Section
open Singular V
open MvPowerSeries (X C coeff constantCoeff HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

variable {U : Type*} [CommRing U] [Algebra K U] [IsDomain U]
  (φ : S K →ₐ[K] U) (c : K)

def onJac : Prop := φ (H_c c) = 0 ∧ φ (deriv x (H_c c)) = 0 ∧
  φ (deriv y (H_c c)) = 0 ∧ φ (deriv z (H_c c)) = 0

omit [CharZero K] in
theorem deriv_X_family (c : K) : deriv x (H_c c) = (2 : S K)*𝕏 := by
  simp only [H_c,G_c,deriv_mul,deriv_add,Leading.series_deriv_sub,Leading.series_deriv_pow,
    Leading.series_deriv_ofNat x 2,deriv_X,deriv_P_ne_t x (by decide),deriv_E_ne_t x (by decide),
    reduceCtorEq,if_false,if_true,Nat.cast_ofNat,map_ofNat,mul_zero,zero_mul,add_zero,
    sub_zero]
  ring

theorem nonzero_two (K U : Type*) [Field K] [CharZero K] [CommRing U]
    [Algebra K U] [Nontrivial U] : (2:U) ≠ 0 := by
  have h := (map_ne_zero_iff (algebraMap K U)
    (algebraMap K U).injective).mpr (by norm_num : (2:K) ≠ 0)
  rwa [map_ofNat] at h

theorem first_partials (h : onJac φ c) :
    φ 𝕏 = 0 ∧ φ (𝕐*ℤz + P_c c) = 0 := by
  obtain ⟨_,hx,_,hz⟩ := h
  rw [deriv_X_family,map_mul,map_ofNat] at hx
  rw [deriv_Z_family,map_mul,map_ofNat] at hz
  exact ⟨(mul_eq_zero.mp hx).resolve_left (nonzero_two K U),
    (mul_eq_zero.mp hz).resolve_left (nonzero_two K U)⟩

theorem double_vanishes (h : onJac φ c) :
    φ (F_c c 𝕐) = 0 ∧ φ (deriv y (F_c c 𝕐)) = 0 := by
  obtain ⟨hx,hz⟩ := first_partials φ c h
  have e := congrArg φ (completed_square c)
  have d := congrArg (fun p : S K => φ (deriv y p)) (completed_square c)
  have xzero := square_vanishes φ hx 𝕐 y
  rw [mul_comm (𝕏^2)] at xzero
  have zzero := square_vanishes φ hz 1 y
  simp only [mul_one] at zzero
  constructor
  · rw [map_add,map_add,xzero.1,zzero.1,zero_add,zero_add,map_mul,h.1,mul_zero] at e
    exact e.symm
  · dsimp only at d
    rw [deriv_add,deriv_add,map_add,map_add,xzero.2,zzero.2,zero_add,zero_add,
      deriv_mul,map_add,map_mul,map_mul,h.1,h.2.2.1,mul_zero,mul_zero,zero_add] at d
    exact d.symm

omit [CharZero K] in
theorem root_dy (c : K) (a b d e f : ℤ) :
    deriv y (𝕐 - (rootCore C 𝕋 c a b d e f)^2) = 1 := by
  have h (j : ℤ) : deriv y (arcCore C 𝕋 j) = 0 := by
    simp only [arcCore,deriv_add,deriv_mul,deriv_C,Leading.series_deriv_sub,
      Leading.series_deriv_pow,deriv_X,reduceCtorEq,if_false,mul_zero,zero_mul,
      zero_add,sub_zero]
  simp only [rootCore,deriv_add,deriv_mul,deriv_C,Leading.series_deriv_sub,
    Leading.series_deriv_pow,deriv_X,h,reduceCtorEq,if_false,if_true,mul_zero,zero_mul,
    zero_add,sub_zero]

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
