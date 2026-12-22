import HigherReconstruction.DiagonalIntegerSign

/-! When the printed MF differential is read with source-first
composition, changing to target-first composition inserts the Koszul
swap. Rephase degree n by (-1)^(n(n+1)/2). Modulo four suffices for
negative degrees as well. No division in the coefficient ring. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Z2
open DiagonalWeights
universe v
variable {M : Type v} [AddCommGroup M]

def brtvDegreePhase31 (n : ℤ) (x : M) : M :=
  if n % 4 = 1 ∨ n % 4 = 2 then -x else x

private theorem printedDegreeModFour31 (n : ℤ) :
    n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega

theorem brtvDegreePhase_zero31 (x : M) : brtvDegreePhase31 0 x = x := by
  simp [brtvDegreePhase31]

theorem brtvDegreePhase_twice31 (n : ℤ) (x : M) :
    brtvDegreePhase31 n (brtvDegreePhase31 n x) = x := by
  by_cases h : n % 4 = 1 ∨ n % 4 = 2 <;> simp [brtvDegreePhase31,h]

theorem brtvDegreePhase_step31 (n : ℤ) (x : M) :
    brtvDegreePhase31 (n+1) (-twist n x) = brtvDegreePhase31 n x := by
  have hs := Int.add_emod n 1 4
  have h₂ : n % 2 = (n % 4) % 2 := by omega
  rcases printedDegreeModFour31 n with h|h|h|h <;>
    simp [brtvDegreePhase31,twist,hs,h₂,h]

theorem brtvDegreePhase_period31 (n : ℤ) (x : M) :
    brtvDegreePhase31 (n+2) x = -brtvDegreePhase31 n x := by
  have hs := Int.add_emod n 2 4
  rcases printedDegreeModFour31 n with h|h|h|h <;>
    simp [brtvDegreePhase31,hs,h]

end HigherReconstruction.PointRecovery.Morita.Z2
end
