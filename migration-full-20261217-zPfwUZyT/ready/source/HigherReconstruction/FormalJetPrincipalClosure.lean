import HigherReconstruction.PeifferJetField
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-! A principal relation is closed in every chosen finite-variable formal
disk. Multiplication by g shifts the exact order when g≠0. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Disk
open AdicCompletion ContactFormal ContactFormal.Adic ContactFormal.Series MvPowerSeries
variable {k J : Type*} [Field k] [Fintype J] [DecidableEq J]
local notation "A" => MvPowerSeries J k
local notation "𝓘" => coordIdeal k J

theorem principal_closed {g f : A}
    (h : ∀ n : ℕ, f ∈ Ideal.span {g} ⊔ 𝓘^n) : f ∈ Ideal.span {g} := by
  by_cases hg : g = 0
  · subst g
    have hf : ∀ n : ℕ, f ∈ 𝓘^n := by simpa using h
    letI : IsAdicComplete 𝓘 A := coordinate_adic_complete
    have z : f = 0 := by
      apply cut_separates (k:=k) 𝓘
      intro n
      rw [map_zero]
      exact (cut_zero (k:=k) 𝓘).mpr (hf n)
    simp [z]
  · let d := g.order.toNat
    have hd : g.order = d := (ENat.coe_toNat (mt MvPowerSeries.order_eq_top_iff.mp hg)).symm
    have choose_at (n : ℕ) : ∃ r : A, f - g*r ∈ 𝓘^(d+n) := by
      obtain ⟨s,hs,t,ht,e⟩ := Submodule.mem_sup.mp (h (d+n))
      obtain ⟨r,hr⟩ := Ideal.mem_span_singleton.mp hs
      exact ⟨r,by rwa [← hr,← e,add_sub_cancel_left]⟩
    choose r hr using choose_at
    letI : IsAdicComplete 𝓘 A := coordinate_adic_complete
    have hc : IsAdicCauchy 𝓘 A r := by
      intro m n hmn
      rw [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top,coord_mem_pow_iff]
      have hmn' : f - g*r n ∈ 𝓘^(d+m) :=
        Ideal.pow_le_pow_right (Nat.add_le_add_left hmn d) (hr n)
      have he : g*(r m-r n) ∈ 𝓘^(d+m) := by
        convert Ideal.sub_mem _ hmn' (hr m) using 1
        ring
      rw [coord_mem_pow_iff,MvPowerSeries.order_mul,hd,ENat.coe_add] at he
      exact (WithTop.add_le_add_iff_left (ENat.coe_ne_top d)).mp he
    obtain ⟨s,hs⟩ := IsPrecomplete.prec' (I:=𝓘) r hc
    apply Ideal.mem_span_singleton.mpr
    refine ⟨s,?_⟩
    apply cut_separates (k:=k) 𝓘
    intro n
    apply Ideal.Quotient.eq.mpr
    have Hs := hs n
    rw [SModEq.sub_mem,Algebra.id.smul_eq_mul,Ideal.mul_top] at Hs
    have he := Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_add_left n d) (hr n))
      (Ideal.mul_mem_left _ g Hs)
    convert he using 1
    ring

#print axioms principal_closed
end HigherReconstruction.ContactDescent.Disk
