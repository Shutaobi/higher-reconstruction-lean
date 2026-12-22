import HigherReconstruction.CompletedDiagonalSpecialization
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Exact Laurent coefficient divisibility and regularity

A regular scalar stays regular under formal series and under the outer
Laurent extension, by checking coefficients. The first diagonal
element 1−s is regular on the actual S before any specialization.
-/

namespace HigherReconstruction.DiagonalRegularCoefficients

open MvPowerSeries FormalDiagonalHessian CompletedDiagonalFormal
open CompletedDiagonalSpecialization LaurentEvaluateOne

noncomputable section

variable {R T σ : Type*} [CommRing R] [CommRing T]

theorem laurent_const_regular (r : R) (hr : ∀ a : R, r * a = 0 → a = 0)
    (F : Periodic R) (h : AddMonoidAlgebra.single 0 r * F = 0) : F = 0 := by
  apply Finsupp.ext
  intro n
  have hc := congrArg (fun G : Periodic R ↦ G n) h
  change ((AddMonoidAlgebra.single 0 r * F) : Periodic R) n = 0 at hc
  rw [AddMonoidAlgebra.single_zero_mul_apply] at hc
  exact hr (F n) hc

theorem series_const_regular (r : R) (hr : ∀ a : R, r * a = 0 → a = 0)
    (F : MvPowerSeries σ R) (h : MvPowerSeries.C r * F = 0) : F = 0 := by
  apply MvPowerSeries.ext
  intro n
  have hc := congrArg (coeff n) h
  rw [coeff_C_mul, map_zero] at hc
  rw [map_zero]
  exact hr (coeff n F) hc

def constant : R →+* Periodic R := AddMonoidAlgebra.singleZeroRingHom

theorem laurent_kernel (f : R →+* T) :
    RingHom.ker (AddMonoidAlgebra.mapRangeRingHom ℤ f) =
      Ideal.map constant (RingHom.ker f) := by
  apply le_antisymm
  · intro F hF
    have hc (n : ℤ) : F n ∈ RingHom.ker f := by
      have h0 : AddMonoidAlgebra.mapRangeRingHom ℤ f F = 0 := hF
      change f (F n) = 0
      rw [← AddMonoidAlgebra.mapRangeRingHom_apply (M := ℤ), h0, Finsupp.zero_apply]
    have hsingle (n : ℤ) :
        AddMonoidAlgebra.single n (F n) ∈ Ideal.map constant (RingHom.ker f) := by
      have hmap := Ideal.mem_map_of_mem constant (hc n)
      have eq : constant (F n) * (AddMonoidAlgebra.single n 1 : Periodic R) =
          AddMonoidAlgebra.single n (F n) := by
        change AddMonoidAlgebra.single 0 (F n) * _ = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      rw [← eq]
      exact Ideal.mul_mem_right _ _ hmap
    have hs : (∑ n ∈ F.support, AddMonoidAlgebra.single n (F n)) = F := Finsupp.sum_single F
    rw [← hs]
    exact Ideal.sum_mem _ fun n _ ↦ hsingle n
  · apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change AddMonoidAlgebra.mapRangeRingHom ℤ f (AddMonoidAlgebra.single 0 r) = 0
    have h : f r = 0 := hr
    rw [AddMonoidAlgebra.mapRangeRingHom_single, h, AddMonoidAlgebra.single_zero]

variable {k I : Type*} [Field k]

theorem ratio_axis_ne_zero : axis k ≠ 0 := by
  intro h
  have hc := congrArg (fun F : Periodic k ↦ F 0) h
  change (1 - AddMonoidAlgebra.single 1 1 : Periodic k) 0 = 0 at hc
  change ((Finsupp.single (0 : ℤ) (1 : k) - Finsupp.single 1 1) : ℤ →₀ k) 0 = 0 at hc
  rw [Finsupp.sub_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne' (by decide : (1 : ℤ) ≠ 0), sub_zero] at hc
  exact one_ne_zero hc

/-- The actual first entry, exactly 1−s, is a nonzerodivisor on S. -/
theorem first_axis_regular (F : S k I) (h : aTuple (k := k) none * F = 0) : F = 0 := by
  rw [axis_actual] at h
  have ha : baseAxis (k := k) (I := I) none = MvPowerSeries.C (axis k) := by
    simp only [baseAxis, ratio, axis, map_sub, map_one]
  rw [ha] at h
  change AddMonoidAlgebra.single 0 (MvPowerSeries.C (axis k)) * F = 0 at h
  refine laurent_const_regular _ (fun G hG ↦ series_const_regular _ ?_ G hG) F h
  intro c hc
  exact (mul_eq_zero.mp hc).resolve_left ratio_axis_ne_zero

#print axioms laurent_kernel
#print axioms ratio_axis_ne_zero
#print axioms first_axis_regular

end

end HigherReconstruction.DiagonalRegularCoefficients

