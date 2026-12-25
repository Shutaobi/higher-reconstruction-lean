import HigherReconstruction.PaperJoins.Sec085PublishedPhysicalDGUniversalPropertiesAtRecognizedCharts
import HigherReconstruction.PaperJoins.Sec085ActualSelectedKellerKarSourceAndFixedBoothExtension
import HigherReconstruction.PaperJoins.Sec085ActualOldTablePreFromGenuineOriginalShiftsAndCones
import HigherReconstruction.DiagonalBRTVTableHomLiftPre31

/-! The quotient on an actual vertex is pretriangulated because the
literal Drinfeld word quotient is, transported by the same genuine
all-graded chart. The same actual completion is pretriangulated
and H-zero idempotent-complete; the latter follows from its old
degree-zero split condition by the actual gradeClass. -/
noncomputable section
namespace HigherReconstruction.Periodic.Cat.DG
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open DiagonalClasses (onH)
open TableHomLift31
open Table.DrinfeldWordExpr31 (constructedLiteralDrinfeld31)
universe u v
set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 1600000
variable {k : Type u} [Field k]

theorem actualChosenPhysicalIntrinsicQPretriangulated42
    {O : Type (u+1)} {C V : HigherReconstruction.Periodic.Cat.{u} O}
    [Enriched k C] [Enriched k V] {A : DG k C} {W : DG k V}
    {q : Functor C V id} (a : Quotient A W q C.Intrinsic)
    (pre : A.chain.table.Pretriangulated)
    (drPre : Drinfeld34PretriangulationOnActualWord85 k)
    (chart : PhysicalLiteralDrinfeldChart85 a) :
    W.chain.table.Pretriangulated := by
  let T := liftTable A.chain.table
  let Q := constructedLiteralDrinfeld31 T C.Intrinsic
  let L := liftTable W.chain.table
  have hp : Q.dg.Pretriangulated := by
    rcases isEmpty_or_nonempty O with h|h
    · constructor
      · intro X _
        exact False.elim (h.false X)
      · intro X _ _
        exact False.elim (h.false X)
    · exact drPre T C.Intrinsic h (liftTable_pretriangulated31 pre)
        (actualLiftedOldIntrinsicFullDGIsPretriangulated85 A pre)
  obtain ⟨_,_,e,_,h⟩ := chart
  let ar : Q.dg.Arrow L :=
    { f := e.extension.map
      one := e.extension.unit
      mul := e.extension.comp
      quasi := fun X Y => Table.quasi_of_bij (e.extension.map X Y) (h X Y) }
  exact pretriangulated_of_liftTable31 W.chain.table
    ((Table.Path.right ar).pre.mp hp)


#print axioms actualChosenPhysicalIntrinsicQPretriangulated42
end HigherReconstruction.Periodic.Cat.DG
end
