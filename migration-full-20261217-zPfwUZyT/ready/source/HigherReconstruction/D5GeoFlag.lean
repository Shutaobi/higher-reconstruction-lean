import HigherReconstruction.D5GeoDrop
import HigherReconstruction.D5GeoPrimeChains
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# The two transverse linear equations cut prime ideals

This is a calculation inside the four-variable parameter ring.
The two evaluations have values back in that same domain.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

open GenericDoubleRoot
variable {K : Type*} [Field K] [CharZero K] {L : Type*} [Field L]

namespace Local
open Singular V Section
open MvPowerSeries (X C HasSubst substAlgHom)
local notation "𝕋" => (X t : S K)
local notation "𝕐" => (X y : S K)
local notation "ℤz" => (X z : S K)
local notation "𝕏" => (X x : S K)

open Height
local instance : IsDomain (S K) := NoZeroDivisors.to_isDomain _
variable (c : K)

def yLine : Ideal (S K) := Ideal.span {relY c}
def yzPlane : Ideal (S K) := addOne (yLine c) (relZ c)
def onY : S K →ₐ[K] S K := (drop y).comp (center c)
def onYZ : S K →ₐ[K] S K := (drop z).comp (onY c)

omit [CharZero K]
theorem y_at : onY c (relY c) = 0 := by
  rw [onY,AlgHom.comp_apply,center_y,drop_X,if_pos rfl]

theorem z_at : onY c (relZ c) = ℤz := by
  rw [onY,AlgHom.comp_apply,center_z,drop_X,if_neg (by decide : z ≠ y)]

theorem y_both : onYZ c (relY c) = 0 := by
  rw [onYZ,AlgHom.comp_apply,y_at,map_zero]

theorem z_both : onYZ c (relZ c) = 0 := by
  rw [onYZ,AlgHom.comp_apply,z_at,drop_X,if_pos rfl]

theorem x_both : onYZ c 𝕏 = 𝕏 := by
  simp [onYZ,onY,center_x,drop_X]

theorem ker_y : yLine c = RingHom.ker (onY c) := by
  apply le_antisymm
  · rw [yLine,Ideal.span_singleton_le_iff_mem,RingHom.mem_ker,y_at]
  · intro f h
    obtain ⟨g,hg⟩ := divide y (center c f)
    change drop y (center c f) = 0 at h
    rw [h,sub_zero] at hg
    have e := congrArg (undo c) hg
    rw [center,undo_forward,map_mul,undo_X,backward_y] at e
    exact Ideal.mem_span_singleton.mpr ⟨_,e⟩

theorem ker_yz : yzPlane c = RingHom.ker (onYZ c) := by
  apply le_antisymm
  · rw [yzPlane,addOne,ker_y,sup_le_iff,Ideal.span_singleton_le_iff_mem]
    constructor
    · intro f h
      rw [RingHom.mem_ker] at h
      rw [RingHom.mem_ker,onYZ,AlgHom.comp_apply,h,map_zero]
    · exact z_both c
  · intro f h
    obtain ⟨g,hg⟩ := divide y (center c f)
    obtain ⟨r,hr⟩ := divide z (onY c f)
    change drop z (onY c f) = 0 at h
    rw [h,sub_zero,onY,AlgHom.comp_apply] at hr
    rw [hr] at hg
    have e := congrArg (undo c) hg
    rw [center,map_sub,undo_forward,map_mul,map_mul,undo_X,undo_X,backward_y,backward_z] at e
    rw [yzPlane,add_one_mem]
    exact ⟨_,Ideal.mem_span_singleton.mpr ⟨_,e⟩⟩

theorem y_prime : (yLine c).IsPrime := by rw [ker_y];exact RingHom.ker_isPrime _
theorem yz_prime : (yzPlane c).IsPrime := by rw [ker_yz];exact RingHom.ker_isPrime _

theorem y_nonzero : relY c ≠ 0 := by
  intro h
  exact nonzero y (K:=K) (by rw [← center_y c,h,map_zero])

theorem z_not_y : relZ c ∉ yLine c := by
  rw [ker_y,RingHom.mem_ker,z_at]
  exact nonzero z

theorem on_axis_both (a : O K) : onYZ c (axis a) = axis a := by
  rw [onYZ,onY,AlgHom.comp_apply,AlgHom.comp_apply,center_axis,
    drop_axis y (by decide),drop_axis z (by decide)]

theorem on_y_value : onYZ c 𝕐 = axis (singSection c 𝕐) := by
  have h := y_both c
  rw [← backward_y,backward,map_sub,on_axis_both,disp,if_neg (by decide : y ≠ t),
    sub_eq_zero] at h
  rw [singSection_X]
  exact h

theorem square_on_plane [CharZero K] : onYZ c (H_c c) = 𝕏^2 := by
  have hy := y_both c
  have hz := z_both c
  have hY : onYZ c 𝕐 ≠ 0 := by
    rw [on_y_value]
    intro h
    have e := congrArg (singSection c) h
    rw [on_axis,map_zero] at e
    exact section_y_ne c e
  have hF : onYZ c (F_c c 𝕐) = 0 := by
    rw [F_double_root,map_mul,map_pow]
    change onYZ c (relY c)^2 * _ = 0
    rw [hy,zero_pow (by decide : 2 ≠ 0),zero_mul]
  have hP : (P_c c : S K) =
      -((b1 C 𝕋 c)^2 * (b3 C 𝕋 c*b4 C 𝕋 c*b5 C 𝕋 c)) := by
    simp only [P_c,roots_core,orderedRoots,List.prod_cons,List.prod_nil,b2_neg]
    ring
  rw [relY,map_sub,sub_eq_zero] at hy
  rw [relZ,map_sub,sub_eq_zero] at hz
  have hd : onYZ c (𝕐*ℤz+P_c c) = 0 := by
    rw [map_add,map_mul,hy,hz,← map_mul,hP,← map_add,add_neg_cancel,map_zero]
  have he := congrArg (onYZ c) (completed_square c)
  rw [map_add,map_add,map_pow,hd,hF,map_mul,map_mul,map_pow,x_both,zero_pow (by decide : 2 ≠ 0),
    add_zero,add_zero] at he
  exact mul_left_cancel₀ hY he

end Local

end HigherReconstruction.D5Contact.Formal.Geometry
