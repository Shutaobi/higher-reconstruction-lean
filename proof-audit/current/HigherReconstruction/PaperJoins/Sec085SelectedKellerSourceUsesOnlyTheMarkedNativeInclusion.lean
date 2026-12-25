import HigherReconstruction.PaperJoins.Sec085NativeMarkedPerfectOperationsGiveOldGenerator
import HigherReconstruction.PaperJoins.Sec085ChosenKellerSourceFromSingleMarkedMoritaArrow

/-! Separate the ordinary Morita model-category fact from any geometric
or old-coordinate claim: a Morita trivial cofibration from a singleton is
quasi-fully faithful; when the target is pretriangulated its representable
objects are generated from the marked image by shifts, cones and summands.
The latter statement concerns native dg tables only. Read the genuine
native finite constructions on the literal old dg table using its exact
three-arrow criterion and put the result into the old single-j factory. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined
open CategoryTheory HHPrimitive.COS HHBarMap.DGSide Periodic PointRecovery.Morita
open Periodic.Cat
open DiagonalTower (Quasi)
set_option autoImplicit false
set_option maxRecDepth 8500
variable {k : Type} [Field k] (F : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 k))

/-- Keller's Morita criterion expressed only in the native data: the
representable generators fully faithfully embed and compactly generate
the target. For a pretriangulated target every finite cone and shift is
represented there; a given target representable is a direct summand of a
finite such object. This is a named input, not a theorem for an
arbitrary choice of the predicate `trivialCof`. -/
def GenuineNativeMoritaMarkedGeneratorCriterion85 : Prop :=
  ∀ (D : AlgebraDG k) (Y : NativeLargeDGCat85 k)
    (j : nativeOriginalLiftedSingleton85 D ⟶ Y),
      F.trivialCof j → Y.dg.Pretriangulated →
      Quasi (j.strict.map PUnit.unit PUnit.unit) ∧
        ∀ X : Y.Obj, Table.NativeMarkedFiniteConstruction85 Y.dg (j.obj PUnit.unit) X

/-- No original-site generation, no old cohom edge and no independent
marked object are supplied. One marked trivial cofibration into the
same selected family and the general native Morita criterion suffice. -/
def actualSelectedKellerSourceFromOneNativeMoritaInclusion85
    (K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k) (D : AlgebraDG k) (rd : DG.NativeKellerSelectedQuotientRead85 K D)
    (criterion : GenuineNativeMoritaMarkedGeneratorCriterion85 F)
    (j : nativeOriginalLiftedSingleton85 D ⟶ nativeOriginalLiftedWorld85 (K.perf D))
    (cof : F.trivialCof j) : ChosenPhysicalKellerRegularSource85 F K D := by
  have pre : (nativeOriginalLiftedWorld85 (K.perf D)).dg.Pretriangulated :=
    TableHomLift31.liftTable_pretriangulated31 rd.sourcePre
  obtain ⟨ff,cell⟩ := criterion D _ j cof pre
  have gen : (K.perf D).G.Generator (j.obj PUnit.unit) :=
    DG.actualOriginalGeneratorFromNativeFiniteMarkedConstruction85
      (K.perf D).B rd.sourceRead (j.obj PUnit.unit) cell
  exact actualChosenKellerSourceFromSingleMarkedMoritaCofibration85 F K D rd j cof ff gen

#print axioms actualSelectedKellerSourceFromOneNativeMoritaInclusion85
end HigherReconstruction.PeifferBar.Adjoined
end
