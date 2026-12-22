import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! A nonzero vector-bundle summand on the actual final completed
resolution cannot disappear on its central surface. This file proves
the closed-image/specialization argument; properness and the locally
free rank read are the precise geometric inputs, not new choices of
vertex summands. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
universe u v
variable {R : Type u} [CommRing R] [IsLocalRing R]
variable {X : Type v} [TopologicalSpace X]

def actualClosedLocalPoint (R : Type u) [CommRing R] [IsLocalRing R] : PrimeSpectrum R :=
  ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩

theorem actualClosedLocalPoint_mem_closure (p : PrimeSpectrum R) :
    actualClosedLocalPoint R ∈ closure ({p} : Set (PrimeSpectrum R)) := by
  rw [PrimeSpectrum.closure_singleton]
  change p.asIdeal ≤ IsLocalRing.maximalIdeal R
  exact IsLocalRing.le_maximalIdeal p.isPrime.ne_top

theorem actualClosedLocalFiber_meets_nonempty_closed (π : X → PrimeSpectrum R)
    (proper_on_points : IsClosedMap π) (S : Set X) (hS : IsClosed S) (hn : S.Nonempty) :
    ∃ x ∈ S, π x = actualClosedLocalPoint R := by
  obtain ⟨x, hx⟩ := hn
  have hi : IsClosed (π '' S) := proper_on_points S hS
  have hsub : ({π x} : Set (PrimeSpectrum R)) ⊆ π '' S := by
    intro y hy
    have e : y = π x := Set.mem_singleton_iff.mp hy
    exact ⟨x, hx, e.symm⟩
  exact (closure_minimal hsub hi) (actualClosedLocalPoint_mem_closure (π x))

theorem actualCentralCut_has_nonzero_rank_of_nonzero_rank
    (π : X → PrimeSpectrum R) (proper_on_points : IsClosedMap π) (t : R)
    (tcentral : t ∈ IsLocalRing.maximalIdeal R)
    (rank : X → ℕ) (zeroRank_open : IsOpen {x : X | rank x = 0})
    (positive_somewhere : ∃ x, rank x ≠ 0) :
    ∃ x, t ∈ (π x).asIdeal ∧ rank x ≠ 0 := by
  let Z : Set X := {x | rank x = 0}
  obtain ⟨x, hx, hπ⟩ :=
    actualClosedLocalFiber_meets_nonempty_closed π proper_on_points Zᶜ
      zeroRank_open.isClosed_compl positive_somewhere
  refine ⟨x, ?_, hx⟩
  rw [hπ]
  exact tcentral

#print axioms actualClosedLocalPoint_mem_closure
#print axioms actualClosedLocalFiber_meets_nonempty_closed
#print axioms actualCentralCut_has_nonzero_rank_of_nonzero_rank
end HigherReconstruction.D5ActualAffine
end
