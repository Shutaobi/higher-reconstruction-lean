import D5ActualOriginalCechRepeatedTupleGeometry
import D5ActualOriginalCechOneLegAfterRename
import D5ActualOriginalCechAllTupleLowDegreeSignedValue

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

theorem nativeD5OriginalEndCechAllTupleDifferential_repeatOne
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1) (i j : Fin 6) :
    let E := nativeActualMeetEndModuleSheaf T
    let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechRepeatedTriple i j)))
    letI : AddCommGroup (A : Type u) := inferInstance
    let y₀ : A :=
      E.val.map (nativeD5OriginalCechRepeatedLegZero K i j).op (c (nativeD5OriginalCechPairIndex j i))
    let y₁ : A :=
      E.val.map (nativeD5OriginalCechRepeatedLegOne K i j).op (c (nativeD5OriginalCechPairIndex i i))
    let y₂ : A :=
      E.val.map (nativeD5OriginalCechRepeatedLegTwo K i j).op (c (nativeD5OriginalCechPairIndex i j))
    (nativeD5OriginalEndCechAllTupleDifferential K T 1 c
      (nativeD5OriginalCechRepeatedTriple i j) : A) = y₀ - y₁ + y₂ := by
  let E := nativeActualMeetEndModuleSheaf T
  let A := E.val.obj (op (nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechRepeatedTriple i j)))
  letI : AddCommGroup (A : Type u) := inferInstance
  have h0 := nativeD5OriginalCechOneLegAfterRename_read K T c (nativeD5OriginalCechRepeatedTriple i j) 0
    (nativeD5OriginalCechRepeatedTriple_drop_zero i j)
  have h1 := nativeD5OriginalCechOneLegAfterRename_read K T c (nativeD5OriginalCechRepeatedTriple i j) 1
    (nativeD5OriginalCechRepeatedTriple_drop_one i j)
  have h2 := nativeD5OriginalCechOneLegAfterRename_read K T c (nativeD5OriginalCechRepeatedTriple i j) 2
    (nativeD5OriginalCechRepeatedTriple_drop_two i j)
  exact (nativeD5OriginalEndCechAllTupleDifferential_oneAt K T c
    (nativeD5OriginalCechRepeatedTriple i j)).trans
      (congrArg₂ (fun x y : A => x + y) (congrArg₂ (fun x y : A => x - y) h0 h1) h2)

#print axioms nativeD5OriginalEndCechAllTupleDifferential_repeatOne
end HigherReconstruction.D5ActualAffine
end
