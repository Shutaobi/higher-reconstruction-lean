import D5ActualOriginalCechRepeatedTupleDifferentialOne

/-! For a closed all-tuple 1-cochain of the same End sheaf, evaluation
at the actual tuple (i,i,i) forces its diagonal pair to vanish. All
three face maps have the same source and target opens. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
universe u

theorem nativeActualSectionsOfOpenEq_trans {X : Scheme.{u}} {A B C : X.Opens}
    (M : X.Modules) (h : A = B) (k : B = C) (x : chartSections A M) :
    nativeActualSectionsOfOpenEq M k (nativeActualSectionsOfOpenEq M h x) =
      nativeActualSectionsOfOpenEq M (h.trans k) x := by
  subst B
  subst C
  rfl

theorem nativeActualSectionsOfOpenEq_readOfHom {X : Scheme.{u}} {A B : X.Opens}
    (M : X.Modules) (h : A = B) (f : B ⟶ A) (x : chartSections A M) :
    nativeActualSectionsOfOpenEq M h x = M.val.map f.op x := by
  rw [nativeActualSectionsOfOpenEq_read]
  exact congrArg (fun p : B ⟶ A => M.val.map p.op x) (Subsingleton.elim _ _)

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)

theorem nativeD5OriginalEndCechAllTupleClosedOne_diagonal
    (c : NativeD5OriginalEndCechAllTupleSlots K T 1)
    (closed : nativeD5OriginalEndCechAllTupleDifferential K T 1 c = 0) (i : Fin 6) :
    c (nativeD5OriginalCechPairIndex i i) = 0 := by
  let E := nativeActualMeetEndModuleSheaf T
  let R := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechRepeatedTriple i i)
  let W := nativeD5OriginalCechTupleOpen K (nativeD5OriginalCechPairIndex i i)
  let f0 : R ⟶ W := nativeD5OriginalCechRepeatedLegZero K i i
  let f1 : R ⟶ W := nativeD5OriginalCechRepeatedLegOne K i i
  let f2 : R ⟶ W := nativeD5OriginalCechRepeatedLegTwo K i i
  let x : chartSections W E := c (nativeD5OriginalCechPairIndex i i)
  let A := E.val.obj (op R)
  letI : AddCommGroup (A : Type u) := inferInstance
  let z : A := E.val.map f0.op x
  have h1 : f1 = f0 := Subsingleton.elim _ _
  have h2 : f2 = f0 := Subsingleton.elim _ _
  have hh : z - z + z = 0 := by
    have hd := congrFun closed (nativeD5OriginalCechRepeatedTriple i i)
    rw [nativeD5OriginalEndCechAllTupleDifferential_repeatOne] at hd
    let z1 : A := E.val.map f1.op x
    let z2 : A := E.val.map f2.op x
    change z - z1 + z2 = (0 : A) at hd
    have hz1 : z1 = z := congrArg
      (fun f : R ⟶ W => (show (A : Type u) from E.val.map f.op x)) h1
    have hz2 : z2 = z := congrArg
      (fun f : R ⟶ W => (show (A : Type u) from E.val.map f.op x)) h2
    rw [hz1, hz2] at hd
    exact hd
  have hz : z = 0 := by simpa only [sub_self, zero_add] using hh
  let q := nativeActualSectionsOfOpenEq E (nativeD5OriginalCechRepeatedTripleOpen K i i).symm
  have hq : q x = z :=
    nativeActualSectionsOfOpenEq_readOfHom E (nativeD5OriginalCechRepeatedTripleOpen K i i).symm f0 x
  exact q.injective ((hq.trans hz).trans (map_zero q).symm)

#print axioms nativeActualSectionsOfOpenEq_trans
#print axioms nativeActualSectionsOfOpenEq_readOfHom
#print axioms nativeD5OriginalEndCechAllTupleClosedOne_diagonal
end HigherReconstruction.D5ActualAffine
end
