import HigherReconstruction.FKConv

/-!
# Regrouping coefficients as a series with one-variable coefficients
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series.Inner
open MvPowerSeries
open scoped Classical
universe u v w
variable {K : Type u} [CommRing K] {J : Type v} {I : Type w}
  (e : (J →₀ ℕ) ≃+ ℕ × (I →₀ ℕ))

def join (F : MvPowerSeries I (PowerSeries K)) : MvPowerSeries J K :=
  fun n => PowerSeries.coeff (e n).1 (MvPowerSeries.coeff (e n).2 F)

theorem join_at (F : MvPowerSeries I (PowerSeries K)) (n : J →₀ ℕ) :
    MvPowerSeries.coeff n (join e F) = PowerSeries.coeff (e n).1 (MvPowerSeries.coeff (e n).2 F) := rfl

def separate (f : MvPowerSeries J K) : MvPowerSeries I (PowerSeries K) :=
  fun d => PowerSeries.mk (fun n => MvPowerSeries.coeff (e.symm (n,d)) f)

theorem separate_at (f : MvPowerSeries J K) (n : ℕ) (d : I →₀ ℕ) :
    PowerSeries.coeff n (MvPowerSeries.coeff d (separate e f)) = MvPowerSeries.coeff (e.symm (n,d)) f := by
  change PowerSeries.coeff n (PowerSeries.mk (fun j => MvPowerSeries.coeff (e.symm (j,d)) f)) = _
  rw [PowerSeries.coeff_mk]

def coefficients : MvPowerSeries J K ≃+* MvPowerSeries I (PowerSeries K) := RingEquiv.symm {
  toFun := join e
  invFun := separate e
  left_inv := by
    intro F
    apply MvPowerSeries.ext
    intro d
    apply PowerSeries.ext
    intro n
    rw [separate_at,join_at,e.apply_symm_apply]
  right_inv := by
    intro f
    apply MvPowerSeries.ext
    intro n
    rw [join_at,separate_at,e.symm_apply_apply]
  map_add' := by
    intro F G
    apply MvPowerSeries.ext
    intro n
    simp only [map_add,join_at]
  map_mul' := by
    intro F G
    apply MvPowerSeries.ext
    intro n
    rw [join_at,MvPowerSeries.coeff_mul,map_sum,MvPowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mul,join_at]
    rw [Finset.sum_comm]
    exact (convolution e
      (fun a b => PowerSeries.coeff a.1 (MvPowerSeries.coeff a.2 F) * PowerSeries.coeff b.1 (MvPowerSeries.coeff b.2 G)) n).symm
}

theorem coefficient (f : MvPowerSeries J K) (n : ℕ) (d : I →₀ ℕ) :
    PowerSeries.coeff n (MvPowerSeries.coeff d (coefficients e f)) = MvPowerSeries.coeff (e.symm (n,d)) f :=
  separate_at e f n d

#print axioms coefficients
#print axioms coefficient

end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series.Inner

