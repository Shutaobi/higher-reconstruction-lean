import HigherReconstruction.PaperJoins.Sec081ActualD5ExhaustiveIntersectionGraph

/-! The four literal nodes in the actual D5 closed fibre are
pairwise distinct. Otherwise a nonedge pair of the actual five
components would meet. This uses the previously checked exhaustive
intersection graph, not a new incidence assumption. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
open GenericDoubleRoot Weyl Singular HROriginalPublishedNamedFibre
universe u
set_option autoImplicit false

private theorem originalD5DistinctEdgesHaveNonedgeEndpoints81 :
    ∀ j k : Fin 4, j ≠ k → ∃ r s : Fin 5,
      (r = closedVReducedTreeTail j ∨ r = closedVReducedTreeHead j) ∧
      (s = closedVReducedTreeTail k ∨ s = closedVReducedTreeHead k) ∧ r ≠ s ∧
      ∀ l : Fin 4, ¬ ((closedVReducedTreeTail l = r ∧ closedVReducedTreeHead l = s) ∨
        (closedVReducedTreeTail l = s ∧ closedVReducedTreeHead l = r)) := by decide

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem originalActualD5FourNodesPairwiseDistinct81 (j k : Fin 4) (hjk : j ≠ k) :
    (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ≠
    (closedVActualNode K c i hi k).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) := by
  intro h
  obtain ⟨r,s,hr,hs,hrs,hn⟩ := originalD5DistinctEdgesHaveNonedgeEndpoints81 j k hjk
  let z := (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K)
  have hR : z ∈ Set.range (closedVActualComponent K c i hi r).base := by
    rcases hr with rfl | rfl
    · exact (originalActualD5NamedNodeOnBothComponents81 K c i hi j).1
    · exact (originalActualD5NamedNodeOnBothComponents81 K c i hi j).2
  have hS : z ∈ Set.range (closedVActualComponent K c i hi s).base := by
    change (closedVActualNode K c i hi j).base (⟨⊥,Ideal.bot_prime⟩ : PrimeSpectrum K) ∈ _
    rw [h]
    rcases hs with rfl | rfl
    · exact (originalActualD5NamedNodeOnBothComponents81 K c i hi k).1
    · exact (originalActualD5NamedNodeOnBothComponents81 K c i hi k).2
  obtain ⟨l,hl,_⟩ := (originalActualD5ExhaustiveNamedIntersectionGraph81 K c i hi r s hrs z).mp ⟨hR,hS⟩
  exact hn l hl

#print axioms originalActualD5FourNodesPairwiseDistinct81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMClosedVSpecialization
end
