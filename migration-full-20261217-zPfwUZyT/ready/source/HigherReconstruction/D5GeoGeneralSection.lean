import HigherReconstruction.D5GeoEliminate
import HigherReconstruction.D5GeoDetermined

/-!
# General surfaces in the actual complete threefold

After normalizing an arbitrary equation with nonzero t-coefficient,
the hyperplane quotient is identified by substitution, and then
the right-equivalence criterion is applied to the resulting equation.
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

variable (r a b d : K)

def plane : S K := C r * 𝕋 + C a * 𝕏 + C b * 𝕐 + C d * ℤz

omit [CharZero K] in
theorem plane_scale (hr : r ≠ 0) :
    plane r a b d = C r * solved (-a/r) (-b/r) (-d/r) := by
  have e (q : K) : (C r : S K) * C (-q/r) = -C q := by
    rw [← map_mul,mul_div_cancel₀ _ hr,map_neg]
  rw [plane,solved,slope,mul_sub,mul_add,mul_add,← mul_assoc (C r) (C (-a/r)),
    ← mul_assoc (C r) (C (-b/r)),← mul_assoc (C r) (C (-d/r)),e,e,e]
  ring

omit [CharZero K] in
theorem plane_span (hr : r ≠ 0) :
    Ideal.span {plane r a b d} = Ideal.span {solved (-a/r) (-b/r) (-d/r)} := by
  rw [plane_scale _ _ _ _ hr,
    Ideal.span_singleton_mul_left_unit ((isUnit_iff_ne_zero.mpr hr).map C)]

abbrev PlaneQuot (f : S K) := S K ⧸ (Ideal.span {plane r a b d} ⊔ Ideal.span {f})

omit [CharZero K] in
def linear_quotient (hr : r ≠ 0) (f : S K) :
    PlaneQuot r a b d f ≃ₐ[K] SurfaceQuot (cut (-a/r) (-b/r) (-d/r) f) :=
  let e : Ideal.span {plane r a b d} ⊔ Ideal.span {f} =
      RingHom.ker (descend (-a/r) (-b/r) (-d/r) f) := by
    rw [descend_ker,plane_span r a b d hr]
  (Ideal.quotientEquivAlgOfEq K e).trans
    (Ideal.quotientKerAlgEquivOfSurjective (descend_surj _ _ _ f))

theorem general_section (bgm : BGM K) (closed : Closed K) (hr : r ≠ 0) (c : K) :
    Nonempty (PlaneQuot r a b d (H_c c) ≃ₐ[K] SurfaceQuot (surf : Ring3 K)) := by
  obtain ⟨e⟩ := cut_equiv bgm closed c (-a/r) (-b/r) (-d/r)
  exact ⟨(linear_quotient r a b d hr (H_c c)).trans e⟩

end Surface

end HigherReconstruction.D5Contact.Formal.Geometry
