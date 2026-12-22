import HigherReconstruction.PeifferFiniteSeries
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! # Locality and Noetherianity of k[[t]] without invoking a PID oracle

The standard mathlib results are PowerSeries.Inverse (IsLocalRing and
isNoetherianRing). Here a short independent proof uses the preceding
coefficient recursion on a single generator, then the least index of
a nonvanishing coefficient in an ideal.
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Series
open PowerSeries
universe u
variable {k : Type u} [Field k]

theorem separated (k : Type u) [Field k] : Separated k (O k) := by
  intro p h
  apply PowerSeries.ext
  intro n
  obtain ⟨q,hq⟩ := h (n+1)
  have d : (X : O k)^(n+1) ∣ p := ⟨q,hq⟩
  rw [X_pow_dvd_iff.mp d n (Nat.lt_succ_self _),map_zero]

theorem unit_of_nonzero (p : O k) (hp : coeff 0 p ≠ 0) : IsUnit p := by
  let digit (x : O k) := coeff 0 x / coeff 0 p
  have step (x : O k) : ∃ y : O k, x = digit x • p + X*y := by
    have d : (X : O k) ∣ x - digit x • p := by
      rw [X_dvd_iff,← coeff_zero_eq_constantCoeff_apply,map_sub,map_smul,smul_eq_mul]
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ hp).symm
    obtain ⟨y,hy⟩ := d
    exact ⟨y,by rw [←hy,add_sub_cancel]⟩
  choose t ht using step
  let r : Rec k (O k) Unit :=
    ⟨fun _ => p,t,fun x _ => digit x,fun x => by simpa [smul_eq_mul] using ht x⟩
  obtain ⟨v,hv⟩ := r.onto (separated k) 1
  change (∑ i : Unit, v i • p) = 1 at hv
  have e : v () * p = 1 := by simpa [smul_eq_mul] using hv
  exact ⟨⟨p,v (),by rw [mul_comm,e],e⟩,rfl⟩

theorem isLocal (k : Type u) [Field k] : IsLocalRing (O k) where
  isUnit_or_isUnit_of_add_one := by
    intro a b h
    by_cases ha : coeff 0 a = 0
    · right
      apply unit_of_nonzero
      intro hb
      have e := congrArg constantCoeff h
      rw [map_add,← coeff_zero_eq_constantCoeff_apply,
        ← coeff_zero_eq_constantCoeff_apply,ha,hb,zero_add,map_one] at e
      exact zero_ne_one e
    · exact Or.inl (unit_of_nonzero a ha)

theorem principal_or_zero (I : Ideal (O k)) :
    I = ⊥ ∨ ∃ n : ℕ, I = Ideal.span {(X : O k)^n} := by
  classical
  by_cases h : ∃ n : ℕ, ∃ p ∈ I, coeff n p ≠ 0
  · right
    let n := Nat.find h
    obtain ⟨u,hu,hn⟩ := Nat.find_spec h
    have all (x : O k) (hx : x ∈ I) : (X : O k)^n ∣ x := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      by_contra ne
      exact Nat.find_min h hi ⟨x,hx,ne⟩
    obtain ⟨v,hv⟩ := all u hu
    have nv : coeff 0 v ≠ 0 := by
      rw [← coeff_mul_X_pow v n 0,zero_add,mul_comm v,← hv]
      exact hn
    obtain ⟨w,hw⟩ := (unit_of_nonzero v nv).exists_right_inv
    have g : (X : O k)^n ∈ I := by
      have e : w * u ∈ I := I.mul_mem_left w hu
      rw [hv,mul_comm w,mul_assoc,hw,mul_one] at e
      exact e
    exact ⟨n,le_antisymm (fun x hx => Ideal.mem_span_singleton.mpr (all x hx))
      (by
        intro y hy
        obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
        rw [mul_comm]
        exact I.mul_mem_left z g)⟩
  · left
    push_neg at h
    apply eq_bot_iff.mpr
    intro x hx
    change x = 0
    exact PowerSeries.ext (fun n => by rw [h n x hx,map_zero])

theorem isNoetherian (k : Type u) [Field k] : IsNoetherianRing (O k) := by
  apply (isNoetherianRing_iff_ideal_fg _).mpr
  intro I
  rcases principal_or_zero I with h|⟨n,h⟩
  · rw [h]; exact Submodule.fg_bot
  · rw [h]; exact Submodule.fg_span_singleton _

#print axioms isLocal
#print axioms isNoetherian
end HigherReconstruction.ResidueDual.Series

