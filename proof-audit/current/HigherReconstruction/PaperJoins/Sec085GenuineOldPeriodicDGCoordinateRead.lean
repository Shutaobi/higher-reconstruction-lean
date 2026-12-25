import HigherReconstruction.PaperJoins.Sec085CanonicalRawWorldAllGradeReadAndConeConvention
import HigherReconstruction.PaperJoins.Sec085GenuineTotalHomAndPhysicalQuotientSquare

/-! A genuine old graded model may use a different totalized raw
table from its native dg coordinates. The read is via an ordinary
embedding with the exact object labels and exact cohomological maps;
all three arrows of the represented triangle are read there.
For a full subcategory the original ambient Test still represents
the original cone. No spurious internal full-subcategory Test is
used, and no arbitrary enlargement of the old triangle relation. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (onH)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k]

structure GenuineOldPeriodicDGRead85 {O : Type v}
    {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C] (A : DG k C) : Prop where
  total : ∀ X Y : O, DirectSum.IsInternal (C.space k X Y)
  coordinates : ∃ (S : Type v) (T : Table.{u,u,v} k S)
    (E : A.chain.table.Embedding T)
    (gr : ∀ (X Y : O) (n : ℤ), T.Hom (E.obj X) (E.obj Y) n ≃+ C.W X Y n),
    (∀ (X Y : O) (n : ℤ) (a : A.chain.table.Hom X Y n),
      (A.gradeClass X Y n a).val = (gr X Y n (onH (E.arrow.f X Y) n a)).val) ∧
    ∀ {X Y Z : O} {a : C.Hom X Y} {b : C.Hom Y Z} {c : C.Hom Z X},
      C.Triangle a b c ↔
        ∃ (p : T.Test (E.obj X) (E.obj Y) (E.obj Z)) (hp : p.represents),
          a = (gr X Y 0 (Table.degreeZero p.f)).val ∧
          b = (gr Y Z 0 (Table.degreeZero p.i)).val ∧
          c = (gr Z X (0+1) (actualNativeTestConnectingClass31 p hp)).val

theorem actualNativeOldWorldHasGenuinePeriodicRead85 {O : Type v}
    (T : Table.{u,u,v} k O) :
    GenuineOldPeriodicDGRead85 (actualNativeTableOldWorld85 T).B := by
  let E := actualNativeTableOldWorldReadEmbedding85 T
  refine ⟨actualNativeOldWorldCohomologicalHomIsInternal85 T,
    ⟨O,T,E,actualNativeTestPeriodicGrade31 T,actualNativeOldWorldGradedRead85 T,?_⟩⟩
  intro X Y Z a b c
  constructor
  · intro h
    exact h.dist
  · rintro ⟨p,hp,ha,hb,hc⟩
    rw [ha,hb,hc]
    exact nativeTestPeriodicTriangle21 p hp

theorem actualNativeFullWorldHasGenuinePeriodicRead85 {O : Type v}
    (T : Table.{u,u,v} k O) (P : O → Prop) :
    GenuineOldPeriodicDGRead85 ((actualNativeTableOldWorld85 T).B.full P) := by
  let I := actualNativeTableOldWorldReadEmbedding85 T
  let E : ((actualNativeTableOldWorld85 T).B.full P).chain.table.Embedding T :=
    { obj := Subtype.val
      arrow :=
        { f := fun X Y => I.arrow.f X.val Y.val
          one := fun X => I.arrow.one X.val
          mul := fun e x y => I.arrow.mul e x y
          quasi := fun X Y => I.arrow.quasi X.val Y.val } }
  refine ⟨actualNativeFullSubcategoryHomIsInternal85 T P,
    ⟨O,T,E,fun X Y n => actualNativeTestPeriodicGrade31 T X.val Y.val n,?_,?_⟩⟩
  · intro X Y n a
    exact actualNativeOldWorldGradedRead85 T X.val Y.val n a
  · intro X Y Z a b c
    constructor
    · intro h
      exact h.dist.dist
    · rintro ⟨p,hp,ha,hb,hc⟩
      rw [ha,hb,hc]
      exact ((actualNativeTableOldWorld85 T).G).full_triangle
        (X:=X) (Y:=Y) (Z:=Z) (nativeTestPeriodicTriangle21 p hp)

#print axioms actualNativeOldWorldHasGenuinePeriodicRead85
#print axioms actualNativeFullWorldHasGenuinePeriodicRead85
end HigherReconstruction.Periodic.Cat.DG
end
