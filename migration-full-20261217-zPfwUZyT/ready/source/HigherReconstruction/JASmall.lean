import HigherReconstruction.JARegular
import HigherReconstruction.IJOrder

/-!
# A normal Noetherian domain of dimension at most three has small singular locus
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime
open D5Contact.Formal.Geometry.Height IsLocalRing
universe u
variable {R : Type u} [CommRing R]
set_option maxHeartbeats 460000
set_option maxRecDepth 3800

open FiniteQuotient FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
variable [IsNoetherianRing R] [IsDomain R]

omit [IsNoetherianRing R] in
/-- A threefold upper bound alone puts the bottom of every two-step
chain in codimension at most one. No catenarity hypothesis is used. -/
theorem short (d : PrimeGrowth.ThreeAbove R) (P Q N : Ideal R)
    (hp : P.IsPrime) (hq : Q.IsPrime) (hn : N.IsPrime) (a : P < Q) (b : Q < N) : Low P := by
  intro T ht tp
  by_contra nz
  exact d ⊥ T P Q N (Ideal.bot_prime) ht hp hq hn (bot_lt_iff_ne_bot.mpr nz) tp a b

theorem small (H : Normal R) (d : PrimeGrowth.ThreeAbove R) :
    DimensionAtMostOne (singularPrimes R) := by
  intro P Q N hp hq hn bad _ _ pq qn
  obtain ⟨h,neg⟩ := bad
  letI := h
  exact neg (regular H P (short d P Q N hp hq hn pq qn))

#print axioms short
#print axioms small
end HigherReconstruction.PeifferBar.Adjoined.Modifying.LowPrime

