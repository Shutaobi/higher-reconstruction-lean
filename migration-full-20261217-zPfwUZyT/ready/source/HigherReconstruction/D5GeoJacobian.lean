import HigherReconstruction.D5GeoShift
import HigherReconstruction.D5GeoSeparation

/-!
# Domain-valued points of the relative Jacobian

A direct complete-ring argument. No Nullstellensatz, generic
properness, or prior finiteness assumption is used.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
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


omit [CharZero K] in
theorem derivative_factor (u v w s : S K) (hu : deriv y u = 1) (hv : deriv y v = 1)
    (hw : deriv y w = 1) (hs : deriv y s = 1) :
    deriv y (u^2*(v*w*s)) = (u+u) * (v*w*s) + u^2 * ((w+v)*s+v*w) := by
  simp only [pow_two,deriv_mul,hu,hv,hw,hs,one_mul,mul_one]

theorem generically_y (h : onJac φ c) (ht : φ 𝕋 ≠ 0) : φ (relY c) = 0 := by
  obtain ⟨hf,hd⟩ := double_vanishes φ c h
  rw [F_double_root,b1,b3,b4,b5,derivative_factor _ _ _ _
    (root_dy c 1 (-1) 2 3 4) (root_dy c 2 1 (-1) 3 4)
    (root_dy c 3 1 (-1) 2 4) (root_dy c 4 1 (-1) 2 3)] at hd
  rw [F_double_root,b1,b3,b4,b5] at hf
  simp only [map_add,map_mul,map_pow] at hd hf
  rw [relY,b1]
  apply only_double _ _ _ _ _ _ _ hf hd
  · rw [map_sub,map_sub,map_pow,map_pow]
    intro e
    exact (distinct φ c ht 2 1 (-1) 3 4 3 1 (-1) 2 4 (by norm_num)) (sub_right_inj.mp e)
  · rw [map_sub,map_sub,map_pow,map_pow]
    intro e
    exact (distinct φ c ht 2 1 (-1) 3 4 4 1 (-1) 2 3 (by norm_num)) (sub_right_inj.mp e)
  · rw [map_sub,map_sub,map_pow,map_pow]
    intro e
    exact (distinct φ c ht 3 1 (-1) 2 4 4 1 (-1) 2 3 (by norm_num)) (sub_right_inj.mp e)

theorem generically_z (h : onJac φ c) (ht : φ 𝕋 ≠ 0) : φ (relZ c) = 0 := by
  have hy := generically_y φ c h ht
  rw [relY,map_sub,sub_eq_zero] at hy
  have hz := (first_partials φ c h).2
  have hp : (P_c c : S K) = -((b1 C 𝕋 c)^2*(b3 C 𝕋 c*b4 C 𝕋 c*b5 C 𝕋 c)) := by
    simp only [P_c,roots_core,orderedRoots,List.prod_cons,List.prod_nil,b2_neg]
    ring
  rw [map_add,map_mul,hy,← map_mul,hp,← map_add,← sub_eq_add_neg,← mul_sub,map_mul,
    map_pow] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (first_ne φ c ht))

omit [CharZero K] [IsDomain U] in
theorem root_special (ht : φ 𝕋 = 0) (a b d e f : ℤ) :
    φ (rootCore C 𝕋 c a b d e f) = 0 := by
  rw [rootCore,map_mul,map_pow,ht,zero_pow (by decide : 2 ≠ 0),zero_mul]

omit [IsDomain U] in
theorem E3_special (ht : φ 𝕋 = 0) : φ (E_c c 3) = 0 := by
  simp [E_c,roots_core,orderedRoots,elemS,readEntry,List.zipWith,b1,b2,b3,b4,b5,
    root_special φ c ht]

theorem special_origin (h : onJac φ c) (ht : φ 𝕋 = 0) : φ 𝕐 = 0 ∧ φ ℤz = 0 := by
  have hf := (double_vanishes φ c h).1
  rw [F_double_root] at hf
  simp only [map_mul,map_pow,map_sub,b1,b3,b4,b5,root_special φ c ht,
    zero_pow (by decide : 2 ≠ 0),sub_zero] at hf
  have hy : φ 𝕐 = 0 := by
    by_contra hu
    exact mul_ne_zero (pow_ne_zero _ hu) (mul_ne_zero (mul_ne_zero hu hu) hu) hf
  have hz := h.2.2.1
  rw [deriv_Y_family] at hz
  simp [hy,E3_special φ c ht] at hz
  exact ⟨hy,hz⟩

theorem eliminated (h : onJac φ c) :
    φ 𝕏 = 0 ∧ φ (relY c) = 0 ∧ φ (relZ c) = 0 := by
  refine ⟨(first_partials φ c h).1,?_⟩
  by_cases ht : φ 𝕋 = 0
  · obtain ⟨hy,hz⟩ := special_origin φ c h ht
    simp [relY,relZ,b1,b3,b4,b5,root_special φ c ht,hy,hz]
  · exact ⟨generically_y φ c h ht,generically_z φ c h ht⟩

theorem through_section (h : onJac φ c) (f : S K) :
    φ f = φ (axis (singSection c f)) := by
  obtain ⟨l,m,n,e⟩ := section_division c f
  obtain ⟨hx,hy,hz⟩ := eliminated φ c h
  conv_lhs => rw [e]
  simp [hx,hy,hz]

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
