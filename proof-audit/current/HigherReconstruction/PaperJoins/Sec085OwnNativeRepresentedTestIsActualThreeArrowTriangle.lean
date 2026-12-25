import HigherReconstruction.PaperJoins.Sec085GenuineOldReadImpliesConeConvention
import HigherReconstruction.PaperJoins.Sec085EveryStrictDGFunctorPreservesActualRepresentedTests

/-! Every test represented inside the source's own chain table
has exactly its own f, i and δ as an original distinguished triangle.
No inverse to the ambient embedding is used. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open DiagonalClasses (onH onH_cls)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1050000
variable {k : Type u} [Field k] {O : Type v}
  {C : HigherReconstruction.Periodic.Cat.{u} O} [Enriched k C]
  (A : DG k C) (rd : GenuineOldPeriodicDGRead85 A) {X Y Z : O}
  (t : A.chain.table.Test X Y Z) (ht : t.represents)

include rd in
theorem actualOwnTableRepresentedTestIsOriginalThreeArrowTriangle85 :
    C.Triangle
      (A.gradeClass X Y 0 (Table.degreeZero t.f)).val
      (A.gradeClass Y Z 0 (Table.degreeZero t.i)).val
      (A.gradeClass Z X (0+1) (actualNativeTestConnectingClass31 t ht)).val := by
  obtain ⟨_,T,E,gr,reads,tri⟩ := rd.coordinates
  let e : Table.StrictConeFunctor31 A.chain.table T E.obj :=
    { map := E.arrow.f, unit := E.arrow.one, comp := E.arrow.mul }
  let s := e.pushTest t
  have hs : s.represents := actualEveryStrictDGMapPreservesRepresentedTests85 t e ht
  apply tri.mpr
  refine ⟨s,hs,?_,?_,?_⟩
  · exact (reads X Y 0 (Table.degreeZero t.f)).trans
      (congrArg (fun z => (gr X Y 0 z).val) (onH_cls (e.map X Y) t.f))
  · exact (reads Y Z 0 (Table.degreeZero t.i)).trans
      (congrArg (fun z => (gr Y Z 0 z).val) (onH_cls (e.map Y Z) t.i))
  · exact (reads Z X (0+1) (actualNativeTestConnectingClass31 t ht)).trans
      (congrArg (fun z => (gr Z X (0+1) z).val)
        (actualEveryStrictDGMapPreservesConnectingClass85 t e ht))

#print axioms actualOwnTableRepresentedTestIsOriginalThreeArrowTriangle85
end HigherReconstruction.Periodic.Cat.DG
end
