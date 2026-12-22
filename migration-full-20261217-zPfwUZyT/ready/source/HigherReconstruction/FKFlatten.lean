import HigherReconstruction.FKConv

/-!
# The multivariate series ring is the iterated one-variable series ring
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [CommRing k] {I : Type v} {J : Type w}



variable (e : (J →₀ ℕ) ≃+ ℕ × (I →₀ ℕ))

def gather (F : PowerSeries (MvPowerSeries I k)) : MvPowerSeries J k :=
  fun n => coeff (e n).2 (PowerSeries.coeff (e n).1 F)

theorem gather_at (F : PowerSeries (MvPowerSeries I k)) (n : J →₀ ℕ) :
    coeff n (gather e F) = coeff (e n).2 (PowerSeries.coeff (e n).1 F) := rfl

def scatter (G : MvPowerSeries J k) : PowerSeries (MvPowerSeries I k) :=
  PowerSeries.mk (fun d => fun a => coeff (e.symm (d,a)) G)

theorem scatter_at (G : MvPowerSeries J k) (d : ℕ) (a : I →₀ ℕ) :
    coeff a (PowerSeries.coeff d (scatter e G)) = coeff (e.symm (d,a)) G := by
  rw [scatter,PowerSeries.coeff_mk]
  rfl

def flatten : PowerSeries (MvPowerSeries I k) ≃+* MvPowerSeries J k where
  toFun := gather e
  invFun := scatter e
  left_inv := by
    intro F
    apply PowerSeries.ext
    intro d
    apply MvPowerSeries.ext
    intro a
    rw [scatter_at,gather_at,e.apply_symm_apply]
  right_inv := by
    intro G
    apply MvPowerSeries.ext
    intro n
    rw [gather_at,scatter_at,e.symm_apply_apply]
  map_add' := by
    intro F G
    apply MvPowerSeries.ext
    intro n
    simp only [map_add,gather_at]
  map_mul' := by
    intro F G
    apply MvPowerSeries.ext
    intro n
    rw [gather_at,PowerSeries.coeff_mul,map_sum,coeff_mul]
    simp only [coeff_mul,gather_at]
    exact (convolution e
      (fun a b => coeff a.2 (PowerSeries.coeff a.1 F) * coeff b.2 (PowerSeries.coeff b.1 G)) n).symm

#print axioms flatten
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

