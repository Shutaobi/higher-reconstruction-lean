import D5ActualOriginalEndCechStacksAllTupleProjection

/-! Regard one genuine face map of a three-tuple as a map to its
literal deleted pair, with the same End sheaf restriction. The only
transport comes from equality of tuple functions. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechOneLegAfterRename (t : Fin 3 → Fin 6) (j : Fin 3)
    {a : Fin 2 → Fin 6} (h : t ∘ j.succAbove = a) :
    nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K a :=
  nativeD5OriginalCechAllTupleDrop K t j ≫
    eqToHom (congrArg (nativeD5OriginalCechTupleOpen K) h)

theorem nativeD5OriginalCechOneLegAfterRename_read (T : (literalSixChartScheme K).Modules)
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1) (t : Fin 3 → Fin 6) (j : Fin 3)
    {a : Fin 2 → Fin 6} (h : t ∘ j.succAbove = a) :
    (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechAllTupleDrop K t j).op
        (c (t ∘ j.succAbove)) =
      (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechOneLegAfterRename K t j h).op
        (c a) := by
  subst a
  have hh : nativeD5OriginalCechAllTupleDrop K t j =
      nativeD5OriginalCechOneLegAfterRename K t j (rfl : t ∘ j.succAbove = t ∘ j.succAbove) :=
    Subsingleton.elim _ _
  exact congrArg
    (fun f : nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove) =>
      (nativeActualMeetEndModuleSheaf T).val.map f.op (c (t ∘ j.succAbove))) hh

#print axioms nativeD5OriginalCechOneLegAfterRename_read
end HigherReconstruction.D5ActualAffine
end
