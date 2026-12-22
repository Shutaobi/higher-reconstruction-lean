import HigherReconstruction.FKFlatten

/-! # Naming every variable of the iterated formal disk
The underlying equivalence is the proven FKFlatten convolution map. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node.Chart
open HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [Field k] {I : Type v} {J : Type w} [Fintype I] [Fintype J]
  (e : Option I ≃ J)

theorem outer_index : separateIndex e (Finsupp.single (e none) 1) = (1,0) := by
  change peel e _ = _
  apply Prod.ext
  · simp [peel]
  · ext i
    simp [peel]

theorem inner_index (i : I) :
    separateIndex e (Finsupp.single (e (some i)) 1) = (0,Finsupp.single i 1) := by
  change peel e _ = _
  apply Prod.ext
  · simp [peel,Finsupp.single_apply]
  · ext j
    simp [peel,Finsupp.single_apply]

theorem flatten_at (f : PowerSeries (MvPowerSeries I k)) (n : J →₀ ℕ) :
    coeff n (flatten (separateIndex e) f) =
    coeff (separateIndex e n).2 (PowerSeries.coeff (separateIndex e n).1 f) := rfl

theorem flatten_var : flatten (k:=k) (separateIndex e) PowerSeries.X = X (e none) := by
  apply MvPowerSeries.ext
  intro n
  rw [flatten_at,PowerSeries.coeff_X,coeff_X]
  have p : n = Finsupp.single (e none) 1 ↔ (separateIndex e n).1 = 1 ∧ (separateIndex e n).2 = 0 := by
    rw [←(separateIndex e).injective.eq_iff,outer_index,Prod.ext_iff]
  simp only [p]
  split
  · rw [coeff_one]
    simp_all
  · rw [map_zero]
    simp_all

theorem flatten_inner (i : I) :
    flatten (k:=k) (separateIndex e) (PowerSeries.C (X i)) = X (e (some i)) := by
  apply MvPowerSeries.ext
  intro n
  rw [flatten_at,PowerSeries.coeff_C,coeff_X]
  have p : n = Finsupp.single (e (some i)) 1 ↔ (separateIndex e n).1 = 0 ∧ (separateIndex e n).2 = Finsupp.single i 1 := by
    rw [←(separateIndex e).injective.eq_iff,inner_index,Prod.ext_iff]
  simp only [p]
  split
  · rw [coeff_X]
    simp_all
  · rw [map_zero]
    simp_all

theorem flatten_coeff (a : k) :
    flatten (separateIndex e) (PowerSeries.C (C a)) = C a := by
  apply MvPowerSeries.ext
  intro n
  rw [flatten_at,PowerSeries.coeff_C,coeff_C]
  have p : n = 0 ↔ (separateIndex e n).1 = 0 ∧ (separateIndex e n).2 = 0 := by
    rw [←(separateIndex e).injective.eq_iff,map_zero,Prod.ext_iff]
    rfl
  simp only [p]
  split
  · rw [coeff_C]
    simp_all
  · rw [map_zero]
    simp_all

#print axioms flatten_var
#print axioms flatten_inner
#print axioms flatten_coeff
end HigherReconstruction.ResidueDual.Node.Chart
