import D5ActualOriginalCechStacksAllTupleDrop
import D5ActualOriginalEndCechStacksTupleDifferential

/-! The restriction from all literal original tuples to strictly
increasing tuples is a signed cochain map on the same End(T).
This is the projection side of Stacks 20.23.4, and does not
assume an alternating-section lift or global acyclicity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

abbrev NativeD5OriginalEndCechAllTupleSlots (n : ℕ) :=
  ∀ t : Fin (n + 1) → Fin 6,
    chartSections (nativeD5OriginalCechTupleOpen K t) (nativeActualMeetEndModuleSheaf T)

def nativeD5OriginalEndCechAllTupleDifferential (n : ℕ)
    (c : NativeD5OriginalEndCechAllTupleSlots K T n) : NativeD5OriginalEndCechAllTupleSlots K T (n + 1) :=
  fun t =>
    let S := nativeActualMeetEndModuleSheaf T
    ∑ j : Fin ((n + 1) + 1), (((-1 : ℤ) ^ (j : ℕ)) •
        S.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove)) :
      chartSections (nativeD5OriginalCechTupleOpen K t) S)

def nativeD5OriginalEndCechAllTupleProjection (n : ℕ) :
    NativeD5OriginalEndCechAllTupleSlots K T n →+ NativeD5OriginalEndCechOrderedSlots K T n where
  toFun c t := c t
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nativeD5OriginalEndCechAllTupleProjection_commutes
    (n : ℕ) (c : NativeD5OriginalEndCechAllTupleSlots K T n) :
    nativeD5OriginalEndCechAllTupleProjection K T (n + 1)
        (nativeD5OriginalEndCechAllTupleDifferential K T n c) =
      nativeD5OriginalEndCechOrderedDifferential K T n
        (nativeD5OriginalEndCechAllTupleProjection K T n c) := by
  funext t
  let E := nativeActualMeetEndModuleSheaf T
  change (nativeD5OriginalEndCechAllTupleProjection K T (n + 1)).toFun
      (nativeD5OriginalEndCechAllTupleDifferential K T n c) t =
    (nativeD5OriginalEndCechOrderedDifferential K T n
      ((nativeD5OriginalEndCechAllTupleProjection K T n).toFun c)) t
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K t))
  letI : AddCommGroup (A : Type u) := inferInstance
  let l (j : Fin ((n + 1) + 1)) : A :=
    E.val.map (nativeD5OriginalCechAllTupleDrop K t j).op (c (t ∘ j.succAbove))
  let r (j : Fin ((n + 1) + 1)) : A :=
    E.val.map (nativeD5OriginalCechTupleDrop K t j).op (c ((Fin.succAboveOrderEmb j).trans t))
  change ((∑ j : Fin ((n + 1) + 1), ((-1 : ℤ) ^ (j : ℕ)) • l j) : A) =
    ((∑ j : Fin ((n + 1) + 1), ((-1 : ℤ) ^ (j : ℕ)) • r j) : A)
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg
    (fun f : nativeD5OriginalCechTupleOpen K t ⟶ nativeD5OriginalCechTupleOpen K (t ∘ j.succAbove) =>
      ((-1 : ℤ) ^ (j : ℕ)) • (E.val.map f.op (c (t ∘ j.succAbove)) : A))
    (nativeD5OriginalCechAllTupleDrop_ordered K t j)

#print axioms nativeD5OriginalEndCechAllTupleProjection
#print axioms nativeD5OriginalEndCechAllTupleProjection_commutes
end HigherReconstruction.D5ActualAffine
end
