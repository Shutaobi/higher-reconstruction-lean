import Mathlib.RingTheory.MvPowerSeries.Inverse
import HigherReconstruction.D5GeoPartials

/-!
# Separation without localizing the complete power series ring

If t survives in an integral quotient, every difference of two
distinct-leading root squares also survives: it is t⁴ times a unit.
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

omit [CharZero K]
def core (c : K) (a b d e f : ℤ) : S K :=
  arcCore C 𝕋 a + C c*𝕋^5*((arcCore C 𝕋 b*arcCore C 𝕋 d)*
    (arcCore C 𝕋 e*arcCore C 𝕋 f))

theorem core_const (a b d e f : ℤ) :
    constantCoeff (core c a b d e f) = (a:K) := by
  simp [core,arcCore]

theorem core_power (a b d e f : ℤ) :
    (rootCore C 𝕋 c a b d e f)^2 = 𝕋^4 * (core c a b d e f)^2 := by
  change (𝕋^2 * core c a b d e f)^2 = _
  rw [mul_pow,← pow_mul]

theorem survives (p : S K) (hp : constantCoeff p ≠ 0) : φ p ≠ 0 := by
  have hu : IsUnit p := MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hp)
  exact (hu.map φ).ne_zero

theorem distinct (ht : φ 𝕋 ≠ 0) (a b d e f a' b' d' e' f' : ℤ)
    (ha : (a:K)^2 ≠ (a':K)^2) :
    φ (rootCore C 𝕋 c a b d e f)^2 ≠ φ (rootCore C 𝕋 c a' b' d' e' f')^2 := by
  apply sub_ne_zero.mp
  rw [← map_pow,← map_pow,← map_sub,core_power,core_power,← mul_sub,map_mul,map_pow]
  apply mul_ne_zero (pow_ne_zero _ ht)
  apply survives
  rw [map_sub,map_pow,map_pow,core_const,core_const]
  exact sub_ne_zero.mpr ha

theorem first_ne (ht : φ 𝕋 ≠ 0) : φ (b1 C 𝕋 c) ≠ 0 := by
  change φ (𝕋^2 * core c 1 (-1) 2 3 4) ≠ 0
  rw [map_mul,map_pow]
  apply mul_ne_zero (pow_ne_zero _ ht)
  apply survives
  rw [core_const]
  simp

theorem only_double (u v w s : U)
    (vw : v ≠ w) (vs : v ≠ s) (ws : w ≠ s)
    (h : u^2 * (v*w*s) = 0)
    (hd : (u+u) * (v*w*s) + u^2 * ((w+v)*s + v*w) = 0) : u = 0 := by
  by_contra un
  have un' := pow_ne_zero 2 un
  have z := (mul_eq_zero.mp h).resolve_left un'
  rw [z,mul_zero,zero_add] at hd
  have d := (mul_eq_zero.mp hd).resolve_left un'
  rcases (mul_eq_zero.mp z) with z | rfl
  · rcases (mul_eq_zero.mp z) with rfl | rfl
    · simp only [add_zero,zero_mul] at d
      exact (mul_ne_zero (Ne.symm vw) (Ne.symm vs)) d
    · simp only [zero_add,mul_zero,add_zero] at d
      exact (mul_ne_zero vw (Ne.symm ws)) d
  · rw [mul_zero,zero_add] at d
    exact (mul_ne_zero vs ws) d

end Section

end HigherReconstruction.D5Contact.Formal.Geometry
