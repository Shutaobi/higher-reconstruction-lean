import D5ActualOriginalCechRepeatedTupleGeometry
import D5ActualOriginalCechOneLegAfterRename

/-! The actual degree-one differential on (i,j,i) is its three
literal named restrictions, with signs +,-,+. Only the same native
End sheaf and the checked repeated-tuple faces occur. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u

private theorem actualThreeTupleAlternatingSum {A : Type*} [AddCommGroup A] (y : Fin 3 → A) :
    (∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ)) • y k) = y 0 - y 1 + y 2 := by
  rw [Fin.sum_univ_three]
  norm_num [sub_eq_add_neg, add_assoc]

variable (K : Type u) [Field K] [CharZero K]

abbrev nativeD5OriginalCechRepeatedLegZero (i j : Fin 6) :=
  nativeD5OriginalCechOneLegAfterRename K (nativeD5OriginalCechRepeatedTriple i j) 0
    (nativeD5OriginalCechRepeatedTriple_drop_zero i j)

abbrev nativeD5OriginalCechRepeatedLegOne (i j : Fin 6) :=
  nativeD5OriginalCechOneLegAfterRename K (nativeD5OriginalCechRepeatedTriple i j) 1
    (nativeD5OriginalCechRepeatedTriple_drop_one i j)

abbrev nativeD5OriginalCechRepeatedLegTwo (i j : Fin 6) :=
  nativeD5OriginalCechOneLegAfterRename K (nativeD5OriginalCechRepeatedTriple i j) 2
    (nativeD5OriginalCechRepeatedTriple_drop_two i j)

variable (T : (literalSixChartScheme K).Modules)
local notation "E" => nativeActualMeetEndModuleSheaf T

theorem nativeD5OriginalEndCechAllTupleDifferential_repeatOne
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1) (i j : Fin 6) :
    nativeD5OriginalEndCechAllTupleDifferential K T 1 c
        (nativeD5OriginalCechRepeatedTriple i j) =
      E.val.map (nativeD5OriginalCechRepeatedLegZero K i j).op (c (nativeD5OriginalCechPairIndex j i)) -
      E.val.map (nativeD5OriginalCechRepeatedLegOne K i j).op (c (nativeD5OriginalCechPairIndex i i)) +
      E.val.map (nativeD5OriginalCechRepeatedLegTwo K i j).op (c (nativeD5OriginalCechPairIndex i j)) := by
  let t := nativeD5OriginalCechRepeatedTriple i j
  let y (k : Fin 3) : chartSections (nativeD5OriginalCechTupleOpen K t) E :=
    E.val.map (nativeD5OriginalCechAllTupleDrop K t k).op (c (t ∘ k.succAbove))
  have h0 : y 0 =
      E.val.map (nativeD5OriginalCechRepeatedLegZero K i j).op (c (nativeD5OriginalCechPairIndex j i)) :=
    nativeD5OriginalCechOneLegAfterRename_read K T c t 0
      (nativeD5OriginalCechRepeatedTriple_drop_zero i j)
  have h1 : y 1 =
      E.val.map (nativeD5OriginalCechRepeatedLegOne K i j).op (c (nativeD5OriginalCechPairIndex i i)) :=
    nativeD5OriginalCechOneLegAfterRename_read K T c t 1
      (nativeD5OriginalCechRepeatedTriple_drop_one i j)
  have h2 : y 2 =
      E.val.map (nativeD5OriginalCechRepeatedLegTwo K i j).op (c (nativeD5OriginalCechPairIndex i j)) :=
    nativeD5OriginalCechOneLegAfterRename_read K T c t 2
      (nativeD5OriginalCechRepeatedTriple_drop_two i j)
  calc
    _ = ∑ k : Fin 3, ((-1 : ℤ) ^ (k : ℕ)) • y k := rfl
    _ = y 0 - y 1 + y 2 := actualThreeTupleAlternatingSum y
    _ = _ := by rw [h0, h1, h2]

#print axioms nativeD5OriginalEndCechAllTupleDifferential_repeatOne
end HigherReconstruction.D5ActualAffine
end
