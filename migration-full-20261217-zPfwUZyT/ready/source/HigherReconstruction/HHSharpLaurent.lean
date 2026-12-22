import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.LinearAlgebra.TensorAlgebra.Basic
import HigherReconstruction.HHSharpGap

/-!
# The Laurent field as the fraction field of k[[t]].

Every fraction is an ordinary power series divided by a power of t. A
common denominator for a finite spanning set would make 1/t integral in
the elementary sense of being a power series; its constant term rules this out.
-/
noncomputable section
namespace HigherReconstruction.HHSharp.Laurent
open scoped nonZeroDivisors
universe u
variable (k : Type u) [Field k]

abbrev O := PowerSeries k
abbrev K := FractionRing (O k)
abbrev T := TensorAlgebra (O k) (K k)
abbrev t : O k := PowerSeries.X

def residue : O k →ₐ[k] k where
  __ := PowerSeries.constantCoeff
  commutes' a := by
    change PowerSeries.constantCoeff (PowerSeries.C a) = a
    rw [PowerSeries.constantCoeff_C]

theorem t_ne : t k ≠ 0 := PowerSeries.X_ne_zero
theorem residue_t : residue k (t k) = 0 := PowerSeries.constantCoeff_X
theorem base_inj : Function.Injective (algebraMap (O k) (K k)) :=
  IsFractionRing.injective (O k) (K k)
theorem base_t_ne : algebraMap (O k) (K k) (t k) ≠ 0 :=
  (map_ne_zero_iff _ (base_inj k)).mpr (t_ne k)

theorem denominator (a : K k) : ∃ (n : ℕ) (b : O k), (t k)^n • a = algebraMap (O k) (K k) b := by
  obtain ⟨s,b,h⟩ := IsLocalization.exists_integer_multiple (O k)⁰ a
  have ne : s.val ≠ 0 := nonZeroDivisors.ne_zero s.property
  have u : IsUnit s.val.divXPowOrder := by
    apply MvPowerSeries.isUnit_iff_constantCoeff.mpr
    exact isUnit_iff_ne_zero.mpr (mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp ne)
  obtain ⟨c,hc⟩ := u.exists_left_inv
  refine ⟨s.val.order.toNat,c*b,?_⟩
  rw [map_mul,h,← Algebra.smul_def,smul_smul]
  have hc' : c*s.val = t k ^ s.val.order.toNat := by
    conv => lhs;rhs;rw [← PowerSeries.X_pow_order_mul_divXPowOrder (f:=s.val)]
    rw [mul_comm (PowerSeries.X ^ _),← mul_assoc,hc,one_mul]
  rw [hc']

theorem t_bijective : Function.Bijective (fun a : K k => t k • a) := by
  simp only [Algebra.smul_def]
  exact ⟨fun _ _ e => mul_left_cancel₀ (base_t_ne k) e,fun y =>
    ⟨(algebraMap (O k) (K k) (t k))⁻¹ * y,mul_inv_cancel_left₀ (base_t_ne k) y⟩⟩

theorem not_finite : ¬ Module.Finite (O k) (K k) := by
  intro h
  obtain ⟨s,hs⟩ := h.fg_top
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finset (O k)⁰ s
  have all (x : K k) : IsLocalization.IsInteger (O k) (b.val • x) := by
    have hx : x ∈ Submodule.span (O k) (↑s : Set (K k)) := by rw [hs]; trivial
    induction hx using Submodule.span_induction with
    | mem v hv => exact hb v hv
    | zero => rw [smul_zero];exact IsLocalization.isInteger_zero
    | add x y _ _ hx hy => rw [smul_add];exact IsLocalization.isInteger_add hx hy
    | smul r v _ hv => rw [smul_comm];exact IsLocalization.isInteger_smul hv
  have ne := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K:=K k) b.property
  obtain ⟨u,hu⟩ := all ((algebraMap (O k) (K k) b.val)⁻¹ *
    (algebraMap (O k) (K k) (t k))⁻¹)
  rw [Algebra.smul_def,mul_inv_cancel_left₀ ne] at hu
  have e : (t k) * u = 1 := base_inj k (by rw [map_mul,hu,map_one,mul_inv_cancel₀ (base_t_ne k)])
  have ee := congrArg (residue k) e
  rw [map_mul,residue_t,zero_mul,map_one] at ee
  exact zero_ne_one ee


end HigherReconstruction.HHSharp.Laurent
