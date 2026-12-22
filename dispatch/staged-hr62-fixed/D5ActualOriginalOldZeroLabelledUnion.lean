import D5ActualCompletedKappaOldZeroRange
import HROriginalKMClosedFibreActualComponentIncidence

/-! The five actual marked component maps and the actual four node
identities descend to the original algebraic Cartan-zero surface
through the genuine exceptional fibre comparison. The final range
equality uses the explicit all-point coverage of the same κ scheme,
not just the knowledge of the incidence graph. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedNamedFibre HROriginalKMClosedVSpecialization
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMMarkedP1
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def actualOriginalOldZeroComponent (a : Fin 5) : markedP1 K ⟶ independentOldZeroCartanScheme K :=
  closedVActualComponent K c i hi a ≫ actualCompletedKappaToIndependentOldZero K c i hi

theorem actualOriginalOldZeroComponent_reads_base (a : Fin 5) :
    actualOriginalOldZeroComponent K c i hi a ≫ independentOldZeroCartanToBase K =
      (closedVActualComponent K c i hi a ≫ publishedCompletedFieldFibre_toField K c i hi (residue c)) ≫
        independentOldZeroClosedOriginPoint K := by
  simp only [actualOriginalOldZeroComponent, Category.assoc, actualCompletedKappaToIndependentOldZero_reads_base]

theorem actualOriginalOldZeroComponent_nodes (e : Fin 4) :
    closedVActualNodeTail K e ≫ actualOriginalOldZeroComponent K c i hi (closedVReducedTreeTail e) =
      closedVActualNodeHead K e ≫ actualOriginalOldZeroComponent K c i hi (closedVReducedTreeHead e) := by
  simp only [actualOriginalOldZeroComponent, ← Category.assoc, closedVActualNodeIncidence]

theorem actualOriginalOldZeroComponent_ranges
    (covers : ∀ z : publishedCompletedFieldFibre K c i hi (residue c),
      ∃ (a : Fin 5) (w : markedP1 K), (closedVActualComponent K c i hi a).base w = z) :
    (⋃ a : Fin 5, Set.range (actualOriginalOldZeroComponent K c i hi a).base) =
      (independentOldZeroCartanToBase K).base ⁻¹' Set.range (independentOldZeroClosedOriginPoint K).base := by
  rw [← actualCompletedKappaToIndependentOldZero_range K c i hi]
  ext x
  constructor
  · intro hx
    obtain ⟨a, w, hw⟩ := Set.mem_iUnion.mp hx
    refine ⟨(closedVActualComponent K c i hi a).base w, ?_⟩
    rw [← Scheme.comp_base_apply]
    exact hw
  · rintro ⟨z, rfl⟩
    obtain ⟨a, w, hw⟩ := covers z
    refine Set.mem_iUnion.mpr ⟨a, w, ?_⟩
    change ((closedVActualComponent K c i hi a) ≫ actualCompletedKappaToIndependentOldZero K c i hi).base w = _
    rw [Scheme.comp_base_apply, hw]

#print axioms actualOriginalOldZeroComponent_reads_base
#print axioms actualOriginalOldZeroComponent_nodes
#print axioms actualOriginalOldZeroComponent_ranges
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
