import HigherReconstruction.D5GeoFunctorial
import HigherReconstruction.D5GeoRegularPair
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Specialize the actual D5 defining equation along the literal
time-axis parameter t = 0. In the central ambient the polynomial is
x² + y z² + y⁴. This is an equation calculation, not a statement
about the closed fibre of the resolution. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
open GenericDoubleRoot Singular Weyl
universe u v

theorem originalD5Family_atZeroRoots {A : Type v} [CommRing A] (x y z : A) :
    familyH (fun _ : Index => (0 : A)) x y z = x^2 + y*z^2 + y^4 := by
  have hF : familyF (fun _ : Index => (0 : A)) = (Polynomial.X : Polynomial A)^5 := by
    calc
      _ = ∏ _ : Fin 5, (Polynomial.X : Polynomial A) := by simp [familyF]
      _ = _ := by simp
  have hG : familyG (fun _ : Index => (0 : A)) = (Polynomial.X : Polynomial A)^4 := by
    rw [familyG, hF]
    ext n
    simp only [Polynomial.coeff_divX, Polynomial.coeff_X_pow]
    by_cases hn : n = 4
    · simp only [if_pos (by omega : n + 1 = 5), if_pos hn]
    · simp only [if_neg (by omega : n + 1 ≠ 5), if_neg hn]
  have hP : orbitProduct (fun _ : Index => (0 : A)) = 0 := by
    simp [orbitProduct]
  simp [familyH, hP, hG]

variable {K : Type u} [Field K] [CharZero K] (c : K)
abbrev canonicalD5CentralEquation : S K :=
  (MvPowerSeries.X V.x)^2 + MvPowerSeries.X V.y*(MvPowerSeries.X V.z)^2 +
    (MvPowerSeries.X V.y)^4

theorem originalD5CentralEquation_reads_under (A : Type v) [CommRing A]
    (f : S K →+* A) (ht : f (MvPowerSeries.X V.t) = 0) :
    f (H_c c) = f (canonicalD5CentralEquation (K := K)) := by
  have ha : f ∘ surfaceArc c = (fun _ : Index => (0 : A)) := by
    unfold surfaceArc
    rw [map_arc, ht]
    funext j
    fin_cases j
    all_goals
      change rootCore (f.comp MvPowerSeries.C) (0 : A) c _ _ _ _ _ = 0
      simp [rootCore]
  rw [← surface_H c, map_H, ha, originalD5Family_atZeroRoots]
  simp only [canonicalD5CentralEquation, map_add, map_mul, map_pow]

def originalD5TimeIdeal (K : Type u) [Field K] : Ideal (S K) :=
  Ideal.span {MvPowerSeries.X V.t}

theorem originalD5CentralEquation_reads_mod_t :
    Ideal.Quotient.mk (originalD5TimeIdeal K) (H_c c) =
      Ideal.Quotient.mk (originalD5TimeIdeal K) (canonicalD5CentralEquation (K := K)) := by
  apply originalD5CentralEquation_reads_under c
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))

#print axioms originalD5Family_atZeroRoots
#print axioms originalD5CentralEquation_reads_under
#print axioms originalD5CentralEquation_reads_mod_t
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMTargetCentralEquation
