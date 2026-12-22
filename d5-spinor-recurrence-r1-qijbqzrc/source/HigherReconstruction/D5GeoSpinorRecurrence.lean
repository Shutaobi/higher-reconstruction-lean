import HigherReconstruction.D5GeoSpinorReflection

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorRecurrence
open CovariantChart
universe u
variable {K : Type u} [Field K]
local notation "S₀" => CoverSeries K
local notation "U₀" => (cubeU : S₀)
local notation "V₀" => (cubeV : S₀)
local notation "W₀" => (w : S₀)
local notation "Y₀" => (coverY : S₀)
local notation "H₀" => (hSum : S₀)
local notation "P₀" => ((cubeU : S₀)^2)
local notation "Q₀" => ((cubeV : S₀)^2)
local notation "C₀" => MvPowerSeries.C

def evenPair (ell : K) (n : ℕ) : S₀ :=
  P₀^n * U₀ + C₀ ell * (Q₀^n * V₀)

def oddPair (ell : K) (n : ℕ) : S₀ :=
  W₀ * (P₀^n * U₀ - C₀ ell * (Q₀^n * V₀))

theorem pair_zero (ell : K) :
    evenPair ell 0 = spinF ell ∧ oddPair ell 0 = spinG ell := by
  simp [evenPair,oddPair,spinF,spinG]

theorem pair_one (ell : K) (he : ell^2 = -1) :
    evenPair ell 1 = H₀ * spinF ell - C₀ ell * Y₀ * spinG ell ∧
    oddPair ell 1 = H₀ * spinG ell + C₀ ell * Y₀^2 * spinF ell := by
  have hC : (C₀ ell : S₀)^2 = -1 := by rw [←map_pow,he,map_neg,map_one]
  constructor
  · unfold evenPair spinF spinG hSum coverY w cubeU cubeV
    simp only [pow_one]
    linear_combination -(coverU : S₀)^3 * (coverV : S₀)^6 * hC
  · unfold oddPair spinF spinG hSum coverY w cubeU cubeV
    simp only [pow_one]
    linear_combination -(coverU : S₀)^4 * (coverV : S₀)^7 * hC

theorem even_recurrence (ell : K) (n : ℕ) :
    evenPair ell (n+2) = H₀ * evenPair ell (n+1) - Y₀^3 * evenPair ell n := by
  have hprod : Y₀^3 = P₀*Q₀ := by unfold coverY w cubeU cubeV; ring
  rw [hprod,hSum]
  simp only [evenPair,pow_succ]
  ring

theorem odd_recurrence (ell : K) (n : ℕ) :
    oddPair ell (n+2) = H₀ * oddPair ell (n+1) - Y₀^3 * oddPair ell n := by
  have hprod : Y₀^3 = P₀*Q₀ := by unfold coverY w cubeU cubeV; ring
  rw [hprod,hSum]
  simp only [oddPair,pow_succ]
  ring

#print axioms pair_zero
#print axioms pair_one
#print axioms even_recurrence
#print axioms odd_recurrence
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.McKay.SpinorRecurrence
end
