import Mathlib.AlgebraicGeometry.OpenImmersion
import D5ActualNamedOldChosenEndStacksInput

/-! The basis of actual Spec-presented opens, with every literal
six-chart tuple intersection in that same basis. The finite family
of tuple intersections alone is not asserted to be a basis. -/
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalStacksAffineBasis : Set ((literalSixChartScheme K).Opens) :=
  {W | Nonempty (NativeActualSpecOpenPresentation W)}

theorem nativeD5OriginalStacksAffineBasis_nbhd
    (V : (literalSixChartScheme K).Opens) (x : literalSixChartScheme K) (hx : x ∈ V) :
    ∃ W ∈ nativeD5OriginalStacksAffineBasis K, x ∈ W ∧ W ≤ V := by
  obtain ⟨A, j, hj, hxj, hjV⟩ :=
    Scheme.exists_affine_mem_range_and_range_subset (U := V) hx
  letI : IsOpenImmersion j := hj
  let W : (literalSixChartScheme K).Opens := j.opensRange
  have hW : W ∈ nativeD5OriginalStacksAffineBasis K := by
    change Nonempty (NativeActualSpecOpenPresentation W)
    exact ⟨⟨A, j, hj, rfl⟩⟩
  refine ⟨W, hW, ?_, ?_⟩
  · change x ∈ Set.range j.base
    exact hxj
  · change Set.range j.base ⊆ (V : Set (literalSixChartScheme K))
    exact hjV

theorem nativeD5OriginalStacksAffineBasis_isBasis :
    Opens.IsBasis (nativeD5OriginalStacksAffineBasis K) :=
  Opens.isBasis_iff_nbhd.mpr
    (fun {V x} hx => nativeD5OriginalStacksAffineBasis_nbhd K V x hx)

theorem nativeD5OriginalStacksAffineBasis_covers_open (V : (literalSixChartScheme K).Opens) :
    ∃ S, S ⊆ nativeD5OriginalStacksAffineBasis K ∧ V = sSup S :=
  Opens.isBasis_iff_cover.mp (nativeD5OriginalStacksAffineBasis_isBasis K) V

theorem nativeD5OriginalStacksAffineBasis_tuple (n : ℕ) (t : Fin (n + 1) → Fin 6) :
    nativeD5OriginalCechTupleOpen K t ∈ nativeD5OriginalStacksAffineBasis K :=
  (nativeD5ActualOldChosenEndStacks_cover_and_affine_tuples K).2 n t

#print axioms nativeD5OriginalStacksAffineBasis_nbhd
#print axioms nativeD5OriginalStacksAffineBasis_isBasis
#print axioms nativeD5OriginalStacksAffineBasis_covers_open
#print axioms nativeD5OriginalStacksAffineBasis_tuple
end HigherReconstruction.D5ActualAffine
