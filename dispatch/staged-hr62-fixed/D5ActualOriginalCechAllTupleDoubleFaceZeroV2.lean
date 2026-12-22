import D5ActualOriginalEndCechStacksAllTupleProjection

/-! At degree zero the two successive deletions of a triple leave
one literal singleton. The paired paths lead to the same original
open, and their composed section maps are equal, even for repeats. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

abbrev nativeD5OriginalCechDoubleDropZero (t : Fin 3 → Fin 6) (j : Fin 3) (k : Fin 2) :
    Fin 1 → Fin 6 := (t ∘ j.succAbove) ∘ k.succAbove

theorem nativeD5OriginalCechDoubleDropZero_last (t : Fin 3 → Fin 6) :
    nativeD5OriginalCechDoubleDropZero t 0 0 = nativeD5OriginalCechDoubleDropZero t 1 0 := by
  funext a
  fin_cases a
  rfl

theorem nativeD5OriginalCechDoubleDropZero_middle (t : Fin 3 → Fin 6) :
    nativeD5OriginalCechDoubleDropZero t 0 1 = nativeD5OriginalCechDoubleDropZero t 2 0 := by
  funext a
  fin_cases a
  rfl

theorem nativeD5OriginalCechDoubleDropZero_first (t : Fin 3 → Fin 6) :
    nativeD5OriginalCechDoubleDropZero t 1 1 = nativeD5OriginalCechDoubleDropZero t 2 1 := by
  funext a
  fin_cases a
  rfl

variable (K : Type u) [Field K] [CharZero K]

def nativeD5OriginalCechDoubleLegZero (t : Fin 3 → Fin 6) (j : Fin 3) (k : Fin 2) :
    nativeD5OriginalCechTupleOpen K t ⟶
      nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechDoubleDropZero t j k) :=
  nativeD5OriginalCechAllTupleDrop K t j ≫ nativeD5OriginalCechAllTupleDrop K (t ∘ j.succAbove) k

variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalCechDoubleLegZero_read
    (b : NativeD5OriginalEndCechAllTupleSlots K T 0) (t : Fin 3 → Fin 6) (j : Fin 3) (k : Fin 2) :
    (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechAllTupleDrop K t j).op
        ((nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechAllTupleDrop K (t ∘ j.succAbove) k).op
          (b (nativeD5OriginalCechDoubleDropZero t j k))) =
      (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechDoubleLegZero K t j k).op
        (b (nativeD5OriginalCechDoubleDropZero t j k)) := by
  let a := (nativeD5OriginalCechAllTupleDrop K (t ∘ j.succAbove) k).op
  let f := (nativeD5OriginalCechAllTupleDrop K t j).op
  let E := nativeActualMeetEndModuleSheaf T
  let F := E.val.presheaf
  let z := b (nativeD5OriginalCechDoubleDropZero t j k)
  change F.map f (F.map a z) = F.map (a ≫ f) z
  exact (congrArg
    (fun g : F.obj (op (nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechDoubleDropZero t j k))) ⟶
      F.obj (op (nativeD5OriginalCechTupleOpen K t)) => g z)
    (F.map_comp a f)).symm

private theorem nativeD5OriginalCechSingletonLeg_congr
    (b : NativeD5OriginalEndCechAllTupleSlots K T 0) (t : Fin 3 → Fin 6)
    {v w : Fin 1 → Fin 6} (h : v = w)
    (f : nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K v)
    (g : nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K w) :
    (nativeActualMeetEndModuleSheaf T).val.map f.op (b v) = (nativeActualMeetEndModuleSheaf T).val.map g.op (b w) := by
  subst w
  let E := nativeActualMeetEndModuleSheaf T
  exact congrArg
    (fun a : nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K v =>
      E.val.map a.op (b v))
    (Subsingleton.elim f g)

theorem nativeD5OriginalCechDoubleLegZero_congr
    (b : NativeD5OriginalEndCechAllTupleSlots K T 0) (t : Fin 3 → Fin 6)
    (j j' : Fin 3) (k k' : Fin 2)
    (h : nativeD5OriginalCechDoubleDropZero t j k = nativeD5OriginalCechDoubleDropZero t j' k') :
    (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechDoubleLegZero K t j k).op
        (b (nativeD5OriginalCechDoubleDropZero t j k)) =
      (nativeActualMeetEndModuleSheaf T).val.map (nativeD5OriginalCechDoubleLegZero K t j' k').op
        (b (nativeD5OriginalCechDoubleDropZero t j' k')) :=
  nativeD5OriginalCechSingletonLeg_congr K T b t h
    (nativeD5OriginalCechDoubleLegZero K t j k) (nativeD5OriginalCechDoubleLegZero K t j' k')

#print axioms nativeD5OriginalCechDoubleDropZero_last
#print axioms nativeD5OriginalCechDoubleDropZero_middle
#print axioms nativeD5OriginalCechDoubleDropZero_first
#print axioms nativeD5OriginalCechDoubleLegZero_read
#print axioms nativeD5OriginalCechDoubleLegZero_congr
end HigherReconstruction.D5ActualAffine
end
