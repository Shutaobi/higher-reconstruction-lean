import HigherReconstruction.D5GeoGradient

/-!
# The ideal test for right six-determinacy

The fourth-power estimate m⁴ ≤ m J implies the required
fifth-power estimate by multiplication.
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

def vars (F : Type*) [Field F] : Ideal (Ring3 F) := Ideal.span {X Axis.x,X Axis.u,X Axis.z}
def jac (g : Ring3 K) : Ideal (Ring3 K) := Ideal.span (Set.range fun i => diff i g)

local notation "𝔞" => vars K
local notation "𝕁" => jac (surf : Ring3 K)

omit [CharZero K] in
theorem coord (i : Axis) : X i ∈ 𝔞 :=
  Ideal.subset_span (by cases i <;> simp)

omit [CharZero K] in
theorem mult (I : Ideal (Ring3 K)) (r : K) (hr : r ≠ 0)
    {f : Ring3 K} (h : C r * f ∈ I) : f ∈ I := by
  have e := I.mul_mem_left (C r⁻¹) h
  rwa [← mul_assoc,← map_mul,inv_mul_cancel₀ hr,map_one,one_mul] at e

theorem in_x : χ ∈ 𝕁 := by
  apply mult _ (2:K) (by norm_num)
  rw [map_ofNat,← dx]
  exact Ideal.subset_span ⟨_,rfl⟩

theorem in_uz : υ * ζ ∈ 𝕁 := by
  apply mult _ (2:K) (by norm_num)
  rw [map_ofNat,← dz]
  exact Ideal.subset_span ⟨_,rfl⟩

omit [CharZero K] in
theorem in_quad : ζ^2 + 4*υ^3 ∈ 𝕁 := by
  rw [← du]
  exact Ideal.subset_span ⟨_,rfl⟩

theorem y_four : υ^4 ∈ 𝔞 * 𝕁 := by
  apply mult _ (4:K) (by norm_num)
  rw [map_ofNat,show (4:Ring3 K)*υ^4 = υ*(ζ^2+4*υ^3)-ζ*(υ*ζ) by ring]
  exact Ideal.sub_mem _ (Ideal.mul_mem_mul (coord _) in_quad) (Ideal.mul_mem_mul (coord _) in_uz)

theorem z_three : ζ^3 ∈ 𝕁 := by
  rw [show ζ^3 = ζ*(ζ^2+4*υ^3)-(4*υ^2)*(υ*ζ) by ring]
  exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ in_quad) (Ideal.mul_mem_left _ _ in_uz)

theorem square_le : 𝔞^2 ≤ 𝕁 ⊔ Ideal.span {υ^2} := by
  let I := 𝕁 ⊔ Ideal.span {υ^2}
  have hJ : 𝕁 ≤ I := le_sup_left
  have hY : υ^2 ∈ I := (show Ideal.span {υ^2} ≤ I from le_sup_right)
    (Ideal.subset_span (by simp))
  have hZ : ζ^2 ∈ I := by
    rw [show ζ^2 = (ζ^2+4*υ^3)-(4*υ)*υ^2 by ring]
    exact I.sub_mem (hJ in_quad) (I.mul_mem_left _ hY)
  rw [pow_two,vars,Ideal.span_mul_span',Ideal.span_le]
  rintro _ ⟨r,hr,s,hs,rfl⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr hs
  change r*s ∈ I
  rcases hr with rfl|rfl|rfl <;> rcases hs with rfl|rfl|rfl
  · exact I.mul_mem_left _ (hJ in_x)
  · exact I.mul_mem_right _ (hJ in_x)
  · exact I.mul_mem_right _ (hJ in_x)
  · exact I.mul_mem_left _ (hJ in_x)
  · rw [←pow_two]; exact hY
  · exact hJ in_uz
  · exact I.mul_mem_left _ (hJ in_x)
  · rw [mul_comm]; exact hJ in_uz
  · rw [←pow_two]; exact hZ

theorem four_le : 𝔞^4 ≤ 𝔞 * 𝕁 := by
  let Y : Ideal (Ring3 K) := Ideal.span {υ^2}
  have hy : Y ≤ 𝔞 := by
    change Ideal.span {υ^2} ≤ 𝔞
    rw [Ideal.span_le]
    rintro p h
    rw [Set.mem_singleton_iff] at h
    rw [h,pow_two]
    exact Ideal.mul_mem_left _ _ (coord _)
  have hy₂ : Y * Y ≤ 𝔞 * 𝕁 := by
    change Ideal.span {υ^2} * Ideal.span {υ^2} ≤ _
    rw [Ideal.span_singleton_mul_span_singleton,show υ^2 * υ^2 = υ^4 by ring,
      Ideal.span_singleton_le_iff_mem]
    exact y_four
  rw [show (4:ℕ) = 2+2 from rfl,pow_add]
  calc
    _ ≤ 𝔞^2 * (𝕁 ⊔ Y) := Ideal.mul_mono_right square_le
    _ ≤ 𝔞 * 𝕁 := by
      rw [Ideal.mul_sup,sup_le_iff]
      refine ⟨Ideal.mul_mono_left (Ideal.pow_le_self (by decide)),?_⟩
      apply (Ideal.mul_mono_left square_le).trans
      rw [Ideal.sup_mul,sup_le_iff,mul_comm 𝕁]
      exact ⟨Ideal.mul_mono_left hy,hy₂⟩

theorem criterion : 𝔞^5 ≤ 𝔞^2 * 𝕁 := by
  rw [show (5:ℕ) = 1+4 from rfl,pow_add,pow_one,pow_two, mul_assoc]
  exact Ideal.mul_mono_right four_le

omit [CharZero K] in
theorem square_mem : surf ∈ 𝔞^2 := by
  rw [surf]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.pow_mem_pow (coord _) _)
    (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (coord _) _)))
      ((Ideal.pow_le_pow_right (by decide : 2 ≤ 4)) (Ideal.pow_mem_pow (coord _) _))

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
