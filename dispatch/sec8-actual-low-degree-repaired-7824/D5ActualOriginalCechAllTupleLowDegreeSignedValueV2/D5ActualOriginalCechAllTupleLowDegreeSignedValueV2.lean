import D5ActualOriginalEndCechStacksAllTupleProjection

/-! Values of the genuine all-tuple differential in degrees zero and
one. The finite signs are evaluated on the actual structured End
section object at the same pair or triple. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechAllTupleDifferential_zeroAt
    (b : NativeD5OriginalEndCechAllTupleSlots K T 0) (t : Fin 2 → Fin 6) :
    let E := nativeActualMeetEndModuleSheaf T
    let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
    letI : AddCommGroup (A : Type u) := inferInstance
    nativeD5OriginalEndCechAllTupleDifferential K T 0 b t =
      E.val.map (nativeD5OriginalCechAllTupleDrop K t 0).op (b (t ∘ (0 : Fin 2).succAbove)) -
      E.val.map (nativeD5OriginalCechAllTupleDrop K t 1).op (b (t ∘ (1 : Fin 2).succAbove)) := by
  let E := nativeActualMeetEndModuleSheaf T
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  letI : AddCommGroup (A : Type u) := inferInstance
  let y (j : Fin 2) : A := E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op
    (b (t ∘ j.succAbove))
  change ((∑ j : Fin 2, ((-1 : ℤ) ^ (j : ℕ)) • y j) : A) = y 0 - y 1
  rw [Fin.sum_univ_two]
  norm_num [sub_eq_add_neg]

theorem nativeD5OriginalEndCechAllTupleDifferential_oneAt
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1) (t : Fin 3 → Fin 6) :
    let E := nativeActualMeetEndModuleSheaf T
    let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
    letI : AddCommGroup (A : Type u) := inferInstance
    nativeD5OriginalEndCechAllTupleDifferential K T 1 c t =
      E.val.map (nativeD5OriginalCechAllTupleDrop K t 0).op (c (t ∘ (0 : Fin 3).succAbove)) -
      E.val.map (nativeD5OriginalCechAllTupleDrop K t 1).op (c (t ∘ (1 : Fin 3).succAbove)) +
      E.val.map (nativeD5OriginalCechAllTupleDrop K t 2).op (c (t ∘ (2 : Fin 3).succAbove)) := by
  let E := nativeActualMeetEndModuleSheaf T
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  letI : AddCommGroup (A : Type u) := inferInstance
  let y (j : Fin 3) : A := E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op
    (c (t ∘ j.succAbove))
  change ((∑ j : Fin 3, ((-1 : ℤ) ^ (j : ℕ)) • y j) : A) = y 0 - y 1 + y 2
  rw [Fin.sum_univ_three]
  norm_num [sub_eq_add_neg, add_assoc]

#print axioms nativeD5OriginalEndCechAllTupleDifferential_zeroAt
#print axioms nativeD5OriginalEndCechAllTupleDifferential_oneAt
end HigherReconstruction.D5ActualAffine
end
