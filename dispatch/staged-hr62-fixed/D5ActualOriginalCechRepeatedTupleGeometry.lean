import D5ActualOriginalCechTuplePermutationSections

/-! The repeated actual tuple (i,j,i) has the literal (i,j) open.
Its three ordered deletions are (j,i), (i,i), and (i,j).
The equalities concern the original opens, not copies. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

abbrev nativeD5OriginalCechPairIndex (i j : Fin 6) : Fin 2 → Fin 6 :=
  Fin.cases i (fun _ => j)

abbrev nativeD5OriginalCechRepeatedTriple (i j : Fin 6) : Fin 3 → Fin 6 :=
  Fin.cases i (nativeD5OriginalCechPairIndex j i)

theorem nativeD5OriginalCechRepeatedTriple_drop_zero (i j : Fin 6) :
    nativeD5OriginalCechRepeatedTriple i j ∘ (0 : Fin 3).succAbove =
      nativeD5OriginalCechPairIndex j i := by
  funext k
  fin_cases k <;> rfl

theorem nativeD5OriginalCechRepeatedTriple_drop_one (i j : Fin 6) :
    nativeD5OriginalCechRepeatedTriple i j ∘ (1 : Fin 3).succAbove =
      nativeD5OriginalCechPairIndex i i := by
  funext k
  fin_cases k <;> rfl

theorem nativeD5OriginalCechRepeatedTriple_drop_two (i j : Fin 6) :
    nativeD5OriginalCechRepeatedTriple i j ∘ (2 : Fin 3).succAbove =
      nativeD5OriginalCechPairIndex i j := by
  funext k
  fin_cases k <;> rfl

theorem nativeD5OriginalCechPair_swap_index (i j : Fin 6) :
    nativeD5OriginalCechPairIndex i j ∘ Equiv.swap (0 : Fin 2) 1 =
      nativeD5OriginalCechPairIndex j i := by
  funext k
  fin_cases k <;> rfl

variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalCechRepeatedTripleOpen (i j : Fin 6) :
    nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechRepeatedTriple i j) =
      nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex i j) := by
  have hs : Finset.univ.image (nativeD5OriginalCechRepeatedTriple i j) =
      Finset.univ.image (nativeD5OriginalCechPairIndex i j) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,rfl⟩
      fin_cases a
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
    · rintro ⟨a,rfl⟩
      fin_cases a
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  calc
    _ = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)
        (Finset.univ.image (nativeD5OriginalCechRepeatedTriple i j)) :=
      nativeD5OriginalCechTupleOpen_support K (nativeD5OriginalCechRepeatedTriple i j)
    _ = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)
        (Finset.univ.image (nativeD5OriginalCechPairIndex i j)) :=
      congrArg (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K)) hs
    _ = _ := (nativeD5OriginalCechTupleOpen_support K (nativeD5OriginalCechPairIndex i j)).symm

theorem nativeD5OriginalCechPairOpen_swap (i j : Fin 6) :
    nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex j i) =
      nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex i j) := by
  rw [← nativeD5OriginalCechPair_swap_index i j]
  exact nativeD5OriginalCechTupleOpen_perm K (nativeD5OriginalCechPairIndex i j)
    (Equiv.swap (0 : Fin 2) 1)

#print axioms nativeD5OriginalCechRepeatedTriple_drop_zero
#print axioms nativeD5OriginalCechRepeatedTriple_drop_one
#print axioms nativeD5OriginalCechRepeatedTriple_drop_two
#print axioms nativeD5OriginalCechRepeatedTripleOpen
#print axioms nativeD5OriginalCechPairOpen_swap
end HigherReconstruction.D5ActualAffine
end
