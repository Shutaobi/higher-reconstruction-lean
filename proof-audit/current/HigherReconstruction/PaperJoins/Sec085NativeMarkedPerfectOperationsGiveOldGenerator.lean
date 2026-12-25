import HigherReconstruction.PaperJoins.Sec085OwnNativeRepresentedTestIsActualThreeArrowTriangle
import HigherReconstruction.DiagonalBRTVPeriod
import HigherReconstruction.DiagonalBRTVTableHomLiftPre31

/-! A finite construction by shifts, retracts and genuine represented
cones at the very same native object implies the original graded
generator property. The predicate below has only finite constructors
on actual arrows, before any geometric or Booth data. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
universe u v w
variable {k : Type u} [Field k] {O : Type w}

/-- Finite perfect generation at a marked object, using genuine cone
tests in this table and degree-zero retractions after an integral
shift. Binary sums are the split cone of zero in a pretriangulated
category. -/
inductive NativeMarkedFiniteConstruction85 (T : Table.{u,v,w} k O) (q : O) : O → Prop where
  | regular : NativeMarkedFiniteConstruction85 T q q
  | shiftedRetract {X Y : O} (n : ℤ) (i : T.Hom X Y n) (p : T.Hom Y X (-n))
      (ip : T.comp (neg_add_cancel n) p i = T.ident X) :
      NativeMarkedFiniteConstruction85 T q Y → NativeMarkedFiniteConstruction85 T q X
  | representedCone {X Y Z : O} (t : T.Test X Y Z) (h : t.represents) :
      NativeMarkedFiniteConstruction85 T q X → NativeMarkedFiniteConstruction85 T q Y →
        NativeMarkedFiniteConstruction85 T q Z

open TableHomLift31 (liftTable liftHGradeEquiv31 liftHGrade_comp31 liftHGrade_ident31
  downTest31 downTest_represents31)

theorem actualFiniteMarkedConstructionReflectsHomUniverseLift85
    (T : Table.{u,v,w} k O) {q X : O} (h : NativeMarkedFiniteConstruction85 (liftTable T) q X) :
    NativeMarkedFiniteConstruction85 T q X := by
  induction h with
  | regular => exact .regular
  | @shiftedRetract X Y n i p h _ ih =>
    obtain ⟨a,ha⟩ := (liftHGradeEquiv31 (T.hom X Y) n).surjective i
    obtain ⟨b,hb⟩ := (liftHGradeEquiv31 (T.hom Y X) (-n)).surjective p
    refine NativeMarkedFiniteConstruction85.shiftedRetract n a b ?_ ih
    apply (liftHGradeEquiv31 (T.hom X X) 0).injective
    rw [liftHGrade_comp31,hb,ha,liftHGrade_ident31]
    exact h
  | representedCone t ht _ _ ix iy =>
    exact .representedCone (downTest31 t) (downTest_represents31 t ht) ix iy

#print axioms actualFiniteMarkedConstructionReflectsHomUniverseLift85
end HigherReconstruction.PointRecovery.Morita.Table

namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open TableHomLift31 (liftTable)
universe u v
variable {k : Type u} [Field k] {O : Type v}
  {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]

theorem actualOriginalGeneratorFromNativeFiniteMarkedConstruction85
    (A : DG k C) (rd : GenuineOldPeriodicDGRead85 A) (q : O)
    (cover : ∀ X : O, Table.NativeMarkedFiniteConstruction85 (liftTable A.chain.table) q X) :
    C.Generator q := by
  intro P hP hq X
  have hx := Table.actualFiniteMarkedConstructionReflectsHomUniverseLift85 A.chain.table (cover X)
  induction hx with
  | regular => exact hq
  | @shiftedRetract X Y n i p h _ ih =>
    refine hP.split (A.gradeClass X Y n i).property (A.gradeClass Y X (-n) p).property ?_ ih
    calc
      _ = (A.gradeClass X X 0 (A.chain.table.comp (neg_add_cancel n) p i)).val :=
        (A.grade_comp (neg_add_cancel n) p i).symm
      _ = (A.gradeClass X X 0 (A.chain.table.ident X)).val :=
        congrArg (fun z => (A.gradeClass X X 0 z).val) h
      _ = _ := A.unitClass X
  | representedCone t ht _ _ ix iy =>
    exact hP.cone (actualOwnTableRepresentedTestIsOriginalThreeArrowTriangle85 A rd t ht) ix iy

#print axioms actualOriginalGeneratorFromNativeFiniteMarkedConstruction85
end HigherReconstruction.Periodic.Cat.DG
end