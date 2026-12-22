import HigherReconstruction.D5GeoPointDetour
import HigherReconstruction.D5GeoTimeCube

/-! The named ordinary comparison preserves t precisely on the diagonal.
All powers starting at 3 are transported nevertheless. This is a statement
about the one constructed comparison, not arbitrary linear identifications. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Moment
open CompletedQuotient
open CompletedGinzburg (finish finish_append composable_append)
open CompletedPathProduct (coeffs sumCuts sumCuts_only_first sumCuts_only_last)

namespace Disk
open GenericDoubleRoot Singular
universe u
variable {K : Type u} [Field K]

open Ordered
attribute [local instance] Ordered.scalars
variable [CharZero K]
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1250000

omit [CharZero K] in
theorem through_chart {a b w : Weyl.Vec (Base K)} (g : Identification a w)
    (h : Identification b w) (u : Space a) (v : Space b) :
    (g.trans h.symm).iso u = v ↔ g.iso u = h.iso v := by
  exact h.iso.symm_apply_eq (x := g.iso u) (y := v)

theorem through_zero (c d : K) (u : Quot c) (v : Quot d) :
    (compare c d).iso u = v ↔ (φ c).iso u = (φ d).iso v :=
  through_chart (φ c) (φ d) u v

theorem marked_time_iff (c d : K) :
    (compare c d).iso (algebraMap (Base K) (Quot c) t) =
      algebraMap (Base K) (Quot d) t ↔ c = d := by
  rw [through_zero]
  constructor
  · intro h
    rw [φ_on_time,φ_on_time] at h
    have eq := congrArg (fun a : Quot (0:K) => algebraMap (Base K) (Quot (0:K)) t - a) h
    simp only [sub_sub_cancel] at eq
    by_contra ne
    have hn : (c-d) * (1/2:K) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr ne) (by norm_num)
    have e : PowerSeries.C ((c-d)*(1/2:K)) • cycle (0:K) = 0 := by
      rw [map_mul,map_sub,sub_mul,sub_smul,sub_eq_zero]
      exact eq
    have q := congrArg (fun y : Quot (0:K) => PowerSeries.C (((c-d)*(1/2:K))⁻¹) • y) e
    dsimp only at q
    rw [← mul_smul,← map_mul,inv_mul_cancel₀ hn,map_one,one_smul,smul_zero] at q
    exact Transfer.ForkTest.nonzero (0:K) q
  · rintro rfl
    rfl

/-- Keep the linear nilpotent term: the coefficient of t² is altered
by −ctz, although t²z itself vanishes. -/
theorem φ_on_square (c : K) :
    (φ c).iso ((algebraMap (Base K) (Quot c) t)^2) =
      (algebraMap (Base K) (Target K) t)^2 - (PowerSeries.C c * t) • cycle (0:K) := by
  have h : Commute (algebraMap (Base K) (Target K) t)
      ((PowerSeries.C c * half) • cycle (0:K)) := Algebra.commutes _ _
  have z : ((PowerSeries.C c * half) • cycle (0:K)) ^ 2 = 0 := by
    rw [_root_.sq,smul_mul_assoc,mul_smul_comm,← _root_.sq,square,smul_zero,smul_zero]
  have g : (2:Target K) * algebraMap (Base K) (Target K) t =
      algebraMap (Base K) (Target K) (2*t) := by rw [map_mul,map_ofNat]
  have v : 2 * (t:Base K) * (PowerSeries.C c * half) = PowerSeries.C c * t := by
    rw [show 2 * (t:Base K) * (PowerSeries.C c * half) =
      PowerSeries.C c * t * (2 * half) by ring,two_mul (half:Base K),halves,mul_one]
  rw [map_pow,φ_on_time,h.sub_sq,z,add_zero,g,← Algebra.smul_def,← mul_smul,v]

theorem marked_square_iff (c d : K) :
    (compare c d).iso ((algebraMap (Base K) (Quot c) t)^2) =
      (algebraMap (Base K) (Quot d) t)^2 ↔ c = d := by
  rw [through_zero,φ_on_square,φ_on_square]
  constructor
  · intro h
    have e : (PowerSeries.C (c-d) * t) • cycle (0:K) = 0 := by
      rw [map_sub,sub_mul,sub_smul,sub_eq_zero]
      have inj (x y a : Target K) (e : a-x = a-y) : x = y := by
        calc
          x = a - (a - x) := (sub_sub_cancel _ _).symm
          _ = a - (a - y) := congrArg (a - ·) e
          _ = y := sub_sub_cancel _ _
      exact inj _ _ _ h
    obtain ⟨v,hv⟩ := (Transfer.ForkTest.annihilator _ _).mp e
    have a : PowerSeries.C (c-d) = (t:Base K) * v := by
      apply mul_left_cancel₀ (show (t:Base K) ≠ 0 from PowerSeries.X_ne_zero)
      rw [mul_comm (t:Base K) (PowerSeries.C _),hv,_root_.sq,mul_assoc]
    apply sub_eq_zero.mp
    simpa only [t,map_mul,PowerSeries.constantCoeff_X,zero_mul,PowerSeries.constantCoeff_C]
      using congrArg PowerSeries.constantCoeff a
  · rintro rfl
    rfl

theorem marked_power_iff (c d : K) (n : ℕ) :
    (compare c d).iso ((algebraMap (Base K) (Quot c) t)^n) =
      (algebraMap (Base K) (Quot d) t)^n ↔ c = d ∨ n = 0 ∨ 3 ≤ n := by
  match n with
  | 0 => simp
  | 1 => simp [marked_time_iff]
  | 2 => rw [marked_square_iff]; simp
  | n+3 =>
    rw [Nat.add_comm n 3]
    exact iff_of_true (compare_power c d n) (Or.inr (Or.inr (Nat.le_add_right 3 n)))

#print axioms through_chart
#print axioms through_zero
#print axioms marked_time_iff
#print axioms φ_on_square
#print axioms marked_square_iff
#print axioms marked_power_iff
end Disk
end Moment
end HigherReconstruction.D5Contact.Formal.Geometry
