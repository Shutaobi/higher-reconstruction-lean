import HigherReconstruction.PeifferPSNoetherian
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

/-!
# Splitting finite multi-indices into an outer exponent and an inner index
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series
open IsLocalRing MvPowerSeries
open scoped Classical
universe u v w
variable {k : Type u} [CommRing k] {I : Type v} {J : Type w}



variable [Fintype I] [Fintype J] (e : Option I ≃ J)

def peel (a : J →₀ ℕ) : ℕ × (I →₀ ℕ) :=
  (a (e none),Finsupp.equivFunOnFinite.symm (fun i => a (e (some i))))

def pack (p : ℕ × (I →₀ ℕ)) : J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => Option.elim (e.symm j) p.1 p.2)

theorem peel_pack (p : ℕ × (I →₀ ℕ)) : peel e (pack e p) = p := by
  apply Prod.ext
  · simp [peel,pack]
  · ext i
    simp [peel,pack]

theorem pack_peel (a : J →₀ ℕ) : pack e (peel e a) = a := by
  ext j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i <;> simp [pack,peel]

def separateIndex : (J →₀ ℕ) ≃+ ℕ × (I →₀ ℕ) where
  toFun := peel e
  invFun := pack e
  left_inv := pack_peel e
  right_inv := peel_pack e
  map_add' a b := by
    apply Prod.ext
    · rfl
    · ext i
      rfl

#print axioms separateIndex
end HigherReconstruction.FiniteQuotient.Recognition.Periodic.Series

