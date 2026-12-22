import HigherReconstruction.D5GeoMomentConstant

/-! The marked isomorphisms preserve all t-powers from the third onwards.
They need not preserve t itself. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
variable {K : Type*} [Field K]

open Ordered
attribute [local instance] Ordered.scalars

variable [CharZero K]

theorem cube (c : K) : T c ^ 3 = (scalar K t)^3 := by
  unfold T
  calc
    _ = (scalar K t)^3 + 3*((scalar K t)^2 * correction c) +
          (3*scalar K t + correction c) * correction c^2 := by ring
    _ = _ := by rw [cor_square, cor_killed, mul_zero, mul_zero, add_zero, add_zero]

theorem eventual_power (c : K) (n : ℕ) :
    T c ^ (3+n) = (scalar K t) ^ (3+n) := by
  induction n with
  | zero => exact cube c
  | succ n ih =>
    rw [← Nat.add_assoc, pow_succ, pow_succ, ih, T, mul_add]
    have h : scalar K t ^ (3+n) * correction c = 0 := by
      rw [show 3+n = 1+n+2 by omega,pow_add,mul_assoc,cor_killed,mul_zero]
    rw [h, add_zero]

theorem φ_power (c : K) (n : ℕ) :
    (φ c).iso ((algebraMap (Base K) (Quot c) t)^(3+n)) =
      algebraMap (Base K) (Target K) t ^ (3+n) := by
  rw [map_pow, show (φ c).iso (algebraMap (Base K) (Quot c) t) = (T c : Target K)
    from (to_zero c).choose_spec.1]
  exact congrArg (fun x : Ctr K => (x : Target K)) (eventual_power c n)

theorem compare_power (c d : K) (n : ℕ) :
    (compare c d).iso ((algebraMap (Base K) (Quot c) t)^(3+n)) =
      algebraMap (Base K) (Quot d) t ^ (3+n) := by
  have hh : (φ d).iso.symm ((φ c).iso ((algebraMap (Base K) (Quot c) t)^(3+n))) =
      algebraMap (Base K) (Quot d) t ^ (3+n) :=
    (AlgEquiv.symm_apply_eq (φ d).iso).mpr ((φ_power c n).trans (φ_power d n).symm)
  exact hh

theorem compare_cube (c d : K) :
    (compare c d).iso ((algebraMap (Base K) (Quot c) t)^3) =
      algebraMap (Base K) (Quot d) t ^ 3 := compare_power c d 0

end Disk

end Moment

end HigherReconstruction.D5Contact.Formal.Geometry
