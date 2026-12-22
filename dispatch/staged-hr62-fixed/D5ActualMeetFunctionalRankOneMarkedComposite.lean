import D5ActualFunctionalRankOneOnOpen
import D5ActualMeetCoefficientModuleMap

/-! The rank-one construction reads the literal composite p ≫ j
when the vector is the section j(1), on the actual meet coefficient.
In particular it preserves the chosen split structure projector
rather than replacing it by a new rank-one idempotent. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X : Scheme.{u}} {T : X.Modules}

theorem nativeActualMeetFunctionalRankOne_unitSection
    (W : X.Opens) (p : T ⟶ nativeStructureModule X) (j : nativeStructureModule X ⟶ T) :
    nativeActualMeetFunctionalRankOne W p (j.val.app (op W) (1 : chartRing W)) =
      nativeActualMeetCoefficientModuleMap W (p ≫ j) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ConcreteCategory.hom_ext
  intro x
  let Z := V.unop ⊓ W
  let C := nativeActualMeetCoefficientSheaf W T
  let m : chartSections W T := j.val.app (op W) (1 : chartRing W)
  let y : chartSections Z T := x
  let t := nativeActualFunctionalAt Z p y
  let jZ : chartRing Z →ₗ[chartRing Z] chartSections Z T := (j.val.app (op Z)).hom
  let r := nativeActualSectionsRestriction W Z inf_le_right T
  let f : op W ⟶ op Z := (homOfLE (inf_le_right : Z ≤ W)).op
  have hm : r m = jZ 1 := by
    have h := (PresheafOfModules.naturality_apply j.val f (1 : chartRing W)).symm
    change r m = jZ ((X.ringCatSheaf.val.map f).hom 1) at h
    exact h.trans (congrArg (fun a : chartRing Z => jZ a) (X.ringCatSheaf.val.map f).hom.map_one)
  have hread : evalLinear V.unop C (nativeActualMeetFunctionalRankOne W p m) x =
      (t • r m : chartSections Z T) :=
    (nativeActualFunctionalRankOneFamily W p m).meetEnd_eval V.unop x
  have hj : jZ t = t • jZ 1 := by
    calc
      _ = jZ (t • (1 : chartRing Z)) :=
        congrArg (fun a : chartRing Z => jZ a) (mul_one t).symm
      _ = _ := jZ.map_smul t 1
  change evalLinear V.unop C (nativeActualMeetFunctionalRankOne W p m) x =
    (nativeActualMeetCoefficientModuleMap W (p ≫ j)).val.app V x
  calc
    _ = (t • r m : chartSections Z T) := hread
    _ = t • jZ 1 := congrArg (fun z : chartSections Z T => t • z) hm
    _ = jZ t := hj.symm
    _ = _ := (nativeActualMeetCoefficientModuleMap_sections W (p ≫ j) V.unop y).symm

#print axioms nativeActualMeetFunctionalRankOne_unitSection
end HigherReconstruction.D5ActualAffine
end
