import HigherReconstruction.PaperJoins.Sec085OriginalSYPreAndKaroubiFromConstructedOrlov
import HigherReconstruction.PaperJoins.Sec085KellerSYActualPretriangulatedAndHZeroKaroubiTransport
import HigherReconstruction.PaperJoins.Sec085CanonicalOriginalSYLeftHalfNoTriangulationPorts
import HigherReconstruction.PaperJoins.Sec085FullOldThickPretriangulatedFromAmbient
import HigherReconstruction.PaperJoins.Sec085FullOldThickHZeroKaroubiFromAmbient
import HigherReconstruction.DiagonalBRTVSummand

/-! Both pretriangulation and Karoubi completeness of the actual full
thick target follow from the original same canonical SY model and
the real ambient Orlov route. Table.Karoubi.closed and ordinary H⁰
idempotent splitting are the very same equation in the genuine
H⁰ category. No unrelated KY choice or extra full-thick axiom. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open CategoryTheory HigherReconstruction.PointRecovery.Morita
open HigherReconstruction.PeifferBar.Adjoined (GenuineHZeroKaroubian85)
open HigherReconstruction.Periodic HigherReconstruction.Periodic.Cat HigherReconstruction.Periodic.Cat.DG
open ResidueDual.Node.Chart
open HigherReconstruction.Characteristic.K.HExt.Polar BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalRight BoundedCoh KoszulBounded31 SYStalk.OmegaCup31
universe u v w
set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 1700000

theorem tableKaroubiClosedHasActualHZeroSplittings85 {k : Type u} [Field k]
    {O : Type w} (T : Table.{u,v,w} k O) (h : Table.Karoubi.closed T) :
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 T) := by
  intro X p hp
  obtain ⟨Y,i,r,hi,hr⟩ := h X.val p hp
  exact ⟨⟨Y⟩,i,r,hi,hr⟩

variable {k I R : Type} [Field k] [Fintype I] [DecidableEq I]
  [CommRing R] [Algebra k R] [IsLocalRing R]

theorem actualOriginalSYOldAmbientPreKar85
    (E : Equation k I R) (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R) (st : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B.chain.table.Pretriangulated ∧
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31 (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B.chain.table) := by
  let T := (actualSYReferenceSingularity31 k (R:=R)).model.dg
  obtain ⟨hp,hk⟩ := actualSYOriginalPreAndKaroubiFromConstructedOrlov85 E hDr cw st
  exact ⟨actualSYOldWorldPretriangulatedFromOriginal85 T hp,
    actualSYOldWorldKaroubiFromOriginalHZero85 T (tableKaroubiClosedHasActualHZeroSplittings85 T hk)⟩

theorem actualOriginalSYOldFullThickTargetPreKar85
    (E : Equation k I R) (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (cw : CW93PublishedFiniteStatement31 k R) (st : NativeDepthSingletonExtendStacks090R31 (P k I)) (Q : (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.O) :
    ((actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B.full ((actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.G.thickOf Q)).chain.table.Pretriangulated ∧
    GenuineHZeroKaroubian85 (Table.OriginalHZeroObj31
      ((actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B.full ((actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.G.thickOf Q)).chain.table) := by
  have amb := actualOriginalSYOldAmbientPreKar85 E hDr cw st
  let P₀ := (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.G.thickOf Q
  let th := (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.G.thickOf_thick Q
  have read : GenuineOldPeriodicDGRead85 (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B :=
    actualNativeOldWorldHasGenuinePeriodicRead85 (actualSYReferenceSingularity31 k (R:=R)).model.dg
  exact ⟨actualFullGenuinelyReadThickPretriangulated85 (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B P₀ th read amb.1,
    actualFullOldThickKaroubiFromAmbient85 (actualOriginalSYChosenFiniteModuleQuotient85 k R).Y.B P₀ th amb.2⟩

#print axioms tableKaroubiClosedHasActualHZeroSplittings85
#print axioms actualOriginalSYOldAmbientPreKar85
#print axioms actualOriginalSYOldFullThickTargetPreKar85
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
