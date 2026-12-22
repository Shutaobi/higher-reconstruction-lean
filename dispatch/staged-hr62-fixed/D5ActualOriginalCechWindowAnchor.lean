import D5ActualOriginalSixLocalizedFaces

/-! The original ordered Čech cover restricted to a genuine open of
the same original scheme. On an open contained in one original chart,
inserting that label changes neither the open nor the restriction of
the actual module sheaf. This is the local anchor for a sheaf-level
Čech contraction, not an assertion about global cohomology. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechWindow (V : (literalSixChartScheme K).Opens)
    (s : Finset (Fin 6)) : (literalSixChartScheme K).Opens :=
  V ⊓ nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s

theorem nativeD5OriginalCechWindow_empty (V : (literalSixChartScheme K).Opens) :
    nativeD5OriginalCechWindow K V ∅ = V := by
  simp [nativeD5OriginalCechWindow, nativeAtlasFiniteIntersection]

theorem nativeD5OriginalCechWindow_finiteFace_union (t s : Finset (Fin 6)) :
    nativeD5OriginalCechWindow K
        (nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) t) s =
      nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) (t ∪ s) := by
  simp only [nativeD5OriginalCechWindow, nativeAtlasFiniteIntersection, Finset.inf_union]

def nativeD5OriginalCechWindow_restriction (V : (literalSixChartScheme K).Opens)
    {s t : Finset (Fin 6)} (h : s ⊆ t) :
    nativeD5OriginalCechWindow K V t ⟶ nativeD5OriginalCechWindow K V s :=
  homOfLE (inf_le_inf le_rfl (nativeAtlasFiniteIntersection_subset (nativeD5OriginalSixOrderedAtlas K) h))

theorem nativeD5OriginalCechWindow_anchor_open (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6)) :
    nativeD5OriginalCechWindow K V (insert a s) = nativeD5OriginalCechWindow K V s := by
  unfold nativeD5OriginalCechWindow nativeAtlasFiniteIntersection
  rw [Finset.inf_insert, ← inf_assoc, inf_eq_left.mpr h]

theorem nativeD5OriginalCechWindow_anchor_actualSectionRestriction
    (T : (literalSixChartScheme K).Modules) (V : (literalSixChartScheme K).Opens)
    (a : Fin 6) (h : V ≤ nativeD5OriginalSixOrderedAtlas K a) (s : Finset (Fin 6)) :
    T.val.presheaf.map (nativeD5OriginalCechWindow_restriction K V (Finset.subset_insert a s)).op =
      T.val.presheaf.map (eqToHom (nativeD5OriginalCechWindow_anchor_open K V a h s)).op :=
  congrArg (fun f : nativeD5OriginalCechWindow K V (insert a s) ⟶ nativeD5OriginalCechWindow K V s =>
    T.val.presheaf.map f.op) (Subsingleton.elim _ _)

#print axioms nativeD5OriginalCechWindow_empty
#print axioms nativeD5OriginalCechWindow_finiteFace_union
#print axioms nativeD5OriginalCechWindow_anchor_open
#print axioms nativeD5OriginalCechWindow_anchor_actualSectionRestriction
end HigherReconstruction.D5ActualAffine
end
