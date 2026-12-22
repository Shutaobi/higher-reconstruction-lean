import D5ActualMeetFunctionalFixedBlock
import D5ActualMeetInsideMorphismRead

/-! Ordinary section coordinates of the actual functional block on
the original product O × T. The existing inside read intertwines
each of the two composition maps, with no affine premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules) (W : X.Opens)

abbrev NativeActualFunctionalOnOpen :=
  chartSections W T →ₗ[chartRing W] chartRing W

def nativeActualFunctionalLinearIntoBlock (f : NativeActualFunctionalOnOpen T W) :
    NativeActualEndOnOpen (nativeActualFunctionalBlockAmbient T) W :=
  ((nativeActualFunctionalBlockUnitInclusion T).val.app (op W)).hom.comp
    (f.comp ((Limits.prod.snd : nativeActualFunctionalBlockAmbient T ⟶ T).val.app (op W)).hom)

def nativeActualFunctionalLinearOutOfBlock
    (g : NativeActualEndOnOpen (nativeActualFunctionalBlockAmbient T) W) :
    NativeActualFunctionalOnOpen T W :=
  ((Limits.prod.fst : nativeActualFunctionalBlockAmbient T ⟶ nativeStructureModule X).val.app (op W)).hom.comp
    (g.comp ((nativeActualFunctionalBlockBundleInclusion T).val.app (op W)).hom)

theorem nativeActualFunctionalLinearOutOfBlock_into (f : NativeActualFunctionalOnOpen T W) :
    nativeActualFunctionalLinearOutOfBlock T W (nativeActualFunctionalLinearIntoBlock T W f) = f := by
  let B := nativeActualFunctionalBlockAmbient T
  let jt := nativeActualFunctionalBlockBundleInclusion T
  let jo := nativeActualFunctionalBlockUnitInclusion T
  let pt : B ⟶ T := Limits.prod.snd
  let po : B ⟶ nativeStructureModule X := Limits.prod.fst
  have ht (x : chartSections W T) : pt.val.app (op W) (jt.val.app (op W) x) = x :=
    congrArg (fun k : T ⟶ T => k.val.app (op W) x) (Limits.prod.lift_snd _ _)
  have ho (x : chartRing W) : po.val.app (op W) (jo.val.app (op W) x) = x :=
    congrArg (fun k : nativeStructureModule X ⟶ nativeStructureModule X => k.val.app (op W) x)
      (Limits.prod.lift_fst _ _)
  apply LinearMap.ext
  intro x
  change po.val.app (op W) (jo.val.app (op W) (f (pt.val.app (op W) (jt.val.app (op W) x)))) = f x
  rw [ht, ho]

theorem nativeActualMeetFunctionalIntoBlock_insideRead (f : NativeActualMeetFunctionalHom T W) :
    nativeActualMeetInsideEndRead W W le_rfl (nativeActualFunctionalBlockAmbient T)
      (nativeActualMeetFunctionalIntoBlock T W f) =
      nativeActualFunctionalLinearIntoBlock T W (nativeActualMeetInsideMorphismRead W W le_rfl f) := by
  rw [← nativeActualMeetInsideMorphismRead_end]
  simp only [nativeActualMeetFunctionalIntoBlock, nativeActualMeetInsideMorphismRead_comp,
    nativeActualMeetInsideMorphismRead_global, nativeActualFunctionalLinearIntoBlock]

theorem nativeActualMeetFunctionalOutOfBlock_insideRead
    (g : End (nativeActualMeetCoefficientSheaf W (nativeActualFunctionalBlockAmbient T))) :
    nativeActualMeetInsideMorphismRead W W le_rfl (nativeActualMeetFunctionalOutOfBlock T W g) =
      nativeActualFunctionalLinearOutOfBlock T W
        (nativeActualMeetInsideEndRead W W le_rfl (nativeActualFunctionalBlockAmbient T) g) := by
  rw [← nativeActualMeetInsideMorphismRead_end]
  simp only [nativeActualMeetFunctionalOutOfBlock, nativeActualMeetInsideMorphismRead_comp,
    nativeActualMeetInsideMorphismRead_global, nativeActualFunctionalLinearOutOfBlock]

#print axioms nativeActualFunctionalLinearOutOfBlock_into
#print axioms nativeActualMeetFunctionalIntoBlock_insideRead
#print axioms nativeActualMeetFunctionalOutOfBlock_insideRead
end HigherReconstruction.D5ActualAffine
end
