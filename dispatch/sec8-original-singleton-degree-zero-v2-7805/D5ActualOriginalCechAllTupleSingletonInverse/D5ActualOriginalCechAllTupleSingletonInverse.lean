import D5ActualOriginalEndCechStacksAllTupleProjection

/-! In degree zero every original singleton tuple is increasing.
The projection's literal inverse evaluates on the same
singleton open of the same End sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

def nativeD5OriginalCechAllSingletonIndex (t : Fin 1 → Fin 6) : StacksIncreasingIndex 6 0 :=
  OrderEmbedding.ofStrictMono t (by
    intro i j hij
    have e : i = j := Fin.ext (by omega)
    exact (hij.ne e).elim)

theorem nativeD5OriginalCechAllSingletonIndex_eta (t : StacksIncreasingIndex 6 0) :
    nativeD5OriginalCechAllSingletonIndex t = t := by
  ext i
  rfl

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

def nativeD5OriginalEndCechAllTupleExtendZero :
    NativeD5OriginalEndCechOrderedSlots K T 0 →+ NativeD5OriginalEndCechAllTupleSlots K T 0 where
  toFun c t := c (nativeD5OriginalCechAllSingletonIndex t)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem nativeD5OriginalEndCechAllTupleProjection_extendZero
    (c : NativeD5OriginalEndCechOrderedSlots K T 0) :
    nativeD5OriginalEndCechAllTupleProjection K T 0 (nativeD5OriginalEndCechAllTupleExtendZero K T c) =
      c := by
  funext t
  change c (nativeD5OriginalCechAllSingletonIndex t) = c t
  have read (a b : StacksIncreasingIndex 6 0) (h : a = b) : HEq (c a) (c b) := by
    cases h
    rfl
  exact eq_of_heq (read (nativeD5OriginalCechAllSingletonIndex t) t
    (nativeD5OriginalCechAllSingletonIndex_eta t))

theorem nativeD5OriginalEndCechAllTupleExtendZero_project
    (c : NativeD5OriginalEndCechAllTupleSlots K T 0) :
    nativeD5OriginalEndCechAllTupleExtendZero K T (nativeD5OriginalEndCechAllTupleProjection K T 0 c) =
      c := by
  funext t
  change c t = c t
  rfl

#print axioms nativeD5OriginalEndCechAllTupleExtendZero
#print axioms nativeD5OriginalEndCechAllTupleProjection_extendZero
#print axioms nativeD5OriginalEndCechAllTupleExtendZero_project
end HigherReconstruction.D5ActualAffine
end
