import Mathlib.RingTheory.MvPowerSeries.Basic

/-! One exact coordinate filter on formal series. The omitted
tail is divisible in the real power-series ring by the declared
power of that variable, with an explicit coefficient shift. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable {K : Type u} [CommRing K]

def formalAxisLow (j : Fin 3) (n : ℕ) (f : MvPowerSeries (Fin 3) K) :
    MvPowerSeries (Fin 3) K :=
  fun d => if d j ≤ n then MvPowerSeries.coeff d f else 0

def formalAxisHigh (j : Fin 3) (n : ℕ) (f : MvPowerSeries (Fin 3) K) :
    MvPowerSeries (Fin 3) K :=
  fun d => MvPowerSeries.coeff (d + Finsupp.single j (n + 1)) f

theorem formalAxisLow_coeff (j : Fin 3) (n : ℕ) (f : MvPowerSeries (Fin 3) K) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (formalAxisLow j n f) = if d j ≤ n then MvPowerSeries.coeff d f else 0 :=
  rfl

theorem formalAxisHigh_coeff (j : Fin 3) (n : ℕ) (f : MvPowerSeries (Fin 3) K) (d : Fin 3 →₀ ℕ) :
    MvPowerSeries.coeff d (formalAxisHigh j n f) =
      MvPowerSeries.coeff (d + Finsupp.single j (n + 1)) f :=
  rfl

theorem formalAxisPow_monomial (j : Fin 3) (n : ℕ) :
    (MvPowerSeries.X j : MvPowerSeries (Fin 3) K)^n =
      MvPowerSeries.monomial (Finsupp.single j n) 1 := by
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_pow, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.coe_monomial]

theorem formalAxisCut_deviation (j : Fin 3) (n : ℕ) (f : MvPowerSeries (Fin 3) K) :
    f - formalAxisLow j n f = (MvPowerSeries.X j)^(n + 1) * formalAxisHigh j n f := by
  apply MvPowerSeries.ext
  intro d
  by_cases h : d j ≤ n
  · have hn : ¬ Finsupp.single j (n + 1) ≤ d := by
      rw [Finsupp.single_le_iff]
      exact not_le.mpr (Nat.lt_succ_of_le h)
    simp only [map_sub, formalAxisLow_coeff, if_pos h, sub_self, formalAxisPow_monomial,
      MvPowerSeries.coeff_monomial_mul, if_neg hn]
  · have hn : Finsupp.single j (n + 1) ≤ d := by
      rw [Finsupp.single_le_iff]
      exact Nat.succ_le_of_lt (lt_of_not_ge h)
    simp only [map_sub, formalAxisLow_coeff, if_neg h, sub_zero, formalAxisPow_monomial,
      MvPowerSeries.coeff_monomial_mul, if_pos hn, one_mul, formalAxisHigh_coeff,
      tsub_add_cancel_of_le hn]

#print axioms formalAxisLow_coeff
#print axioms formalAxisCut_deviation
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
