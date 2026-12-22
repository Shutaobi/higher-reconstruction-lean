import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Operations

/-! A finite family of branch reads detects nilpotence after
localizing at the actual open denominator. Also a nilpotent
element of a principal localization has a nilpotent numerator. -/
open scoped BigOperators
noncomputable section
namespace HigherReconstruction.HROriginalKMCechLocalizationNil
universe u v
variable {A : Type u} [CommRing A]

def cechAwayMap {B : Type u} [CommRing B] (d : A) (f : A →+* B) :
    Localization.Away d →+* Localization.Away (f d) :=
  IsLocalization.Away.lift (g := (algebraMap B (Localization.Away (f d))).comp f) d
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f d)) (f d))

theorem cechAwayMap_read {B : Type u} [CommRing B] (d : A) (f : A →+* B) (a : A) :
    cechAwayMap d f (algebraMap A (Localization.Away d) a) =
      algebraMap B (Localization.Away (f d)) (f a) :=
  IsLocalization.Away.lift_eq (g := (algebraMap B (Localization.Away (f d))).comp f) d
    (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (f d)) (f d)) a

theorem cechAway_nilpotent_of_all {I : Type v} [Fintype I] {B : I → Type u} [∀ j, CommRing (B j)]
    (d : A) (f : ∀ j, A →+* B j)
    (hbase : ∀ a : A, (∀ j, f j a = 0) → IsNilpotent a)
    (z : Localization.Away d) (hzero : ∀ j, cechAwayMap d (f j) z = 0) :
    IsNilpotent z := by
  classical
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (S := Localization.Away d) d z
  have hf (j : I) : ∃ m : ℕ, f j d ^ m * f j a = 0 := by
    let S := Localization.Away (f j d)
    let m := cechAwayMap d (f j)
    let φ := algebraMap (B j) S
    have h : m (z * (algebraMap A (Localization.Away d)) d ^ n) =
        m ((algebraMap A (Localization.Away d)) a) := congrArg m ha
    rw [m.map_mul, m.map_pow, show m z = 0 from hzero j, zero_mul] at h
    have h' : φ (f j a) = φ 0 :=
      ((cechAwayMap_read d (f j) a).symm.trans h.symm).trans φ.map_zero.symm
    obtain ⟨m',hm'⟩ := IsLocalization.Away.exists_of_eq (S := S) (f j d) h'
    exact ⟨m',hm'.trans (mul_zero _)⟩
  choose N hN using hf
  let M : ℕ := ∑ j, N j
  have hN' (j : I) : f j (d^M*a)=0 := by
    have hle : N j ≤ M := Finset.single_le_sum (fun k _ => Nat.zero_le (N k)) (Finset.mem_univ j)
    rw [map_mul,map_pow, show M=(M-N j)+N j from (Nat.sub_add_cancel hle).symm, pow_add,
      mul_assoc, hN j, mul_zero]
  let φ := algebraMap A (Localization.Away d)
  obtain ⟨k,hk⟩ := (hbase (d^M*a) hN').map φ
  have he : φ (d^M*a) = φ d ^ (M+n)*z := by
    rw [map_mul,map_pow, ← ha, pow_add]
    ring
  rw [he,mul_pow] at hk
  have hu : IsUnit ((φ d ^ (M+n))^k) :=
    ((IsLocalization.Away.algebraMap_isUnit (S := Localization.Away d) d).pow (M+n)).pow k
  exact ⟨k,hu.mul_left_cancel (hk.trans (mul_zero _).symm)⟩

theorem cechAway_nilpotent_numerator (d : A) (z : Localization.Away d) (hz : IsNilpotent z) :
    ∃ (m : ℕ) (a : A), IsNilpotent a ∧
      z * (algebraMap A (Localization.Away d)) d ^ m = algebraMap A (Localization.Away d) a := by
  let φ := algebraMap A (Localization.Away d)
  obtain ⟨n,a,ha⟩ := IsLocalization.Away.surj (S := Localization.Away d) d z
  obtain ⟨k,hk⟩ := hz
  have hka : φ (a^k) = φ 0 := by
    change φ (a^k) = φ 0
    rw [map_pow, ← ha, mul_pow, hk, zero_mul, map_zero]
  obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq (S := Localization.Away d) d hka
  have hm' : d^m*a^k=0 := hm.trans (mul_zero _)
  refine ⟨m+n,d^m*a,⟨k+1,?_⟩,?_⟩
  · calc
      _ = (d^m)^k*a*(d^m*a^k) := by simp only [mul_pow,pow_succ]; ring
      _ = 0 := by rw [hm',mul_zero]
  · change z*φ d^(m+n) = φ (d^m*a)
    rw [map_mul,map_pow, ← ha, pow_add]
    ring

#print axioms cechAway_nilpotent_of_all
#print axioms cechAway_nilpotent_numerator
end HigherReconstruction.HROriginalKMCechLocalizationNil
