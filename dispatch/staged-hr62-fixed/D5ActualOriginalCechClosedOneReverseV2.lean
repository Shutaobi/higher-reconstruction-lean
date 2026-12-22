import D5ActualOriginalCechClosedOneDiagonal

/-! Closed degree-one cochains are antisymmetric under actual pair
reversal. Evaluate on (i,j,i) after the actual (i,i) coordinate
has been shown to vanish. No homotopy or derived comparison is used. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechAllTupleClosedOne_reverse
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1)
    (closed : nativeD5OriginalEndCechAllTupleDifferential K T 1 c = 0) (i j : Fin 6) :
    nativeActualSectionsOfOpenEq (nativeActualMeetEndModuleSheaf T) (nativeD5OriginalCechPairOpen_swap K i j)
        (c (nativeD5OriginalCechPairIndex j i)) =
      -c (nativeD5OriginalCechPairIndex i j) := by
  let E := nativeActualMeetEndModuleSheaf T
  let R := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechRepeatedTriple i j)
  let W := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex i j)
  let A := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex j i)
  let C := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex i i)
  let f0 : R ⟶ A := nativeD5OriginalCechRepeatedLegZero K i j
  let f1 : R ⟶ C := nativeD5OriginalCechRepeatedLegOne K i j
  let f2 : R ⟶ W := nativeD5OriginalCechRepeatedLegTwo K i j
  let x : chartSections W E := c (nativeD5OriginalCechPairIndex i j)
  let y : chartSections A E := c (nativeD5OriginalCechPairIndex j i)
  let h : A = W := nativeD5OriginalCechPairOpen_swap K i j
  let k : R = W := nativeD5OriginalCechRepeatedTripleOpen K i j
  let sw := nativeActualSectionsOfOpenEq E h
  let g := nativeActualSectionsOfOpenEq E k.symm
  have h0 : g (sw y) = E.val.map f0.op y :=
    (nativeActualSectionsOfOpenEq_trans E h k.symm y).trans
      (nativeActualSectionsOfOpenEq_readOfHom E (h.trans k.symm) f0 y)
  have h2 : g x = E.val.map f2.op x :=
    nativeActualSectionsOfOpenEq_readOfHom E k.symm f2 x
  let B := E.val.obj (op R)
  letI : AddCommGroup (B : Type u) := inferInstance
  have hd : (E.val.map f0.op y : B) + (E.val.map f2.op x : B) = 0 := by
    have hh := congrFun closed (nativeD5OriginalCechRepeatedTriple i j)
    rw [nativeD5OriginalEndCechAllTupleDifferential_repeatOne] at hh
    change (E.val.map f0.op y : B) -
      (E.val.map f1.op (c (nativeD5OriginalCechPairIndex i i)) : B) + (E.val.map f2.op x : B) = 0 at hh
    have hz : E.val.map f1.op (c (nativeD5OriginalCechPairIndex i i)) = 0 := by
      rw [nativeD5OriginalEndCechAllTupleClosedOne_diagonal K T c closed i]
      exact (E.val.map f1.op).hom.map_zero
    rwa [hz, sub_zero] at hh
  change sw y = -x
  apply g.injective
  rw [map_neg]
  calc
    _ = (g (sw y) + g x) - g x := by simp
    _ = _ := by rw [h0, h2, hd, zero_sub]

#print axioms nativeD5OriginalEndCechAllTupleClosedOne_reverse
end HigherReconstruction.D5ActualAffine
end
