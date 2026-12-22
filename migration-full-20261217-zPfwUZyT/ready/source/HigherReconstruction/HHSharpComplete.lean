import HigherReconstruction.HHSharpLaurent
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

/-!
# All degree-zero hypotheses really hold for the Laurent example.

Noetherianity follows from the smallest order occurring in an ideal.
Completeness follows by taking the i-th coefficient of the (i+1)-st
representative; no completeness input for the tensor algebra is used.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

open PowerSeries

theorem order_mem (J : Ideal (O k)) (a : O k) (ha : a ∈ J) (ne : a ≠ 0) :
    t k ^ a.order.toNat ∈ J := by
  have hu : IsUnit a.divXPowOrder := MvPowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (mt constantCoeff_divXPowOrder_eq_zero_iff.mp ne))
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  have e : a * v = t k ^ a.order.toNat := by
    conv => lhs;lhs;rw [← X_pow_order_mul_divXPowOrder (f:=a)]
    rw [mul_assoc,hv,mul_one]
  exact e ▸ J.mul_mem_right v ha

theorem principal (J : Ideal (O k)) : J = ⊥ ∨ ∃ n : ℕ, J = Ideal.span {t k ^ n} := by
  classical
  by_cases h : ∃ n : ℕ, t k ^ n ∈ J
  · right
    refine ⟨Nat.find h,le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Nat.find_spec h)))⟩
    intro a ha
    rw [Ideal.mem_span_singleton]
    by_cases z : a=0
    · rw [z];exact dvd_zero _
    exact (pow_dvd_pow (t k) (Nat.find_min' h (order_mem k J a ha z))).trans X_pow_order_dvd
  · left
    apply bot_unique
    intro a ha
    rw [Submodule.mem_bot]
    exact Classical.byContradiction fun z => h ⟨_,order_mem k J a ha z⟩

theorem noetherian : IsNoetherianRing (O k) := by
  constructor
  intro J
  rcases principal k J with rfl | ⟨n,rfl⟩
  · exact Submodule.fg_bot
  · exact Submodule.fg_span_singleton _

theorem local_ring : IsLocalRing (O k) := inferInstanceAs (IsLocalRing (MvPowerSeries Unit k))
attribute [local instance] local_ring

abbrev maximal := IsLocalRing.maximalIdeal (O k)

theorem maximal_iff (a : O k) : a ∈ maximal k ↔ residue k a = 0 := by
  change ¬ IsUnit a ↔ _
  exact ⟨fun h => Classical.byContradiction fun ne =>
    h (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne)),
    fun h u => (u.map (residue k)).ne_zero h⟩

theorem maximal_span : maximal k = Ideal.span {t k} := by
  ext a
  rw [maximal_iff,Ideal.mem_span_singleton]
  exact X_dvd_iff.symm

theorem residue_onto : Function.Surjective (residue k) :=
  fun x => ⟨algebraMap k (O k) x, (residue k).commutes x⟩

theorem congr_iff (n : ℕ) (x y : O k) :
    x ≡ y [SMOD (maximal k ^ n • ⊤ : Submodule (O k) (O k))] ↔
      ∀ i, i < n → coeff i x = coeff i y := by
  rw [SModEq.sub_mem]
  change x-y ∈ (maximal k ^ n • (⊤ : Ideal (O k))) ↔ _
  rw [Ideal.smul_eq_mul,Ideal.mul_top,maximal_span,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]
  change (PowerSeries.X ^ n ∣ x-y) ↔ _
  simp only [X_pow_dvd_iff,map_sub,sub_eq_zero]

theorem complete : IsAdicComplete (maximal k) (O k) := by
  haveI : IsHausdorff (maximal k) (O k) := by
    constructor
    intro x hx
    ext i
    exact (congr_iff k (i+1) _ _).mp (hx (i+1)) i (by omega)
  haveI : IsPrecomplete (maximal k) (O k) := by
    constructor
    intro f hf
    refine ⟨PowerSeries.mk fun i => coeff i (f (i+1)),?_⟩
    intro n
    apply (congr_iff k _ _ _).mpr
    intro i hi
    rw [coeff_mk]
    exact ((congr_iff k (i+1) _ _).mp (hf (show i+1 ≤ n by omega)) i (by omega)).symm

  exact {}

theorem degree_zero :
    Module.Finite (O k) (O k) ∧ IsNoetherianRing (O k) ∧ IsLocalRing (O k) ∧
    IsAdicComplete (maximal k) (O k) ∧ Function.Surjective (residue k) ∧
    ∀ a, a ∈ maximal k ↔ residue k a = 0 :=
  ⟨inferInstance,noetherian k,local_ring k,complete k,residue_onto k,maximal_iff k⟩

end HigherReconstruction.HHSharp.Laurent
