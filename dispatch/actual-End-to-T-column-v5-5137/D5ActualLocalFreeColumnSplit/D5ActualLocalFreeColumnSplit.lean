import D5ActualSectionsEndFaceComposition
import D5ActualStructureModuleUnitNormalization
import Mathlib.Algebra.Module.LinearMap.End

/-! The actual structure summand gives an additive column/retraction on each
affine End slot. Normalize the coefficient of the column to the actual
section ring, not an attempted new ring structure on a ModuleCat carrier. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

private def nativeActualLocalFreeColumnCoefficient
    (p : T ⟶ nativeStructureModule X) (U : X.Opens) :
    chartSections U T →ₗ[chartRing U] chartRing U where
  toFun x := p.val.app (op U) x
  map_add' x y := (p.val.app (op U)).hom.map_add x y
  map_smul' a x := (p.val.app (op U)).hom.map_smul a x

def nativeActualLocalFreeColumn (p : T ⟶ nativeStructureModule X) (U : X.Opens) :
    chartSections U T →+ NativeActualEndOnOpen T U where
  toFun x := (nativeActualLocalFreeColumnCoefficient p U).smulRight x
  map_zero' := LinearMap.smulRight_zero (nativeActualLocalFreeColumnCoefficient p U)
  map_add' x z := LinearMap.ext fun y =>
    smul_add (nativeActualLocalFreeColumnCoefficient p U y) x z

def nativeActualLocalFreeColumnRead (j : nativeStructureModule X ⟶ T) (U : X.Opens) :
    NativeActualEndOnOpen T U →+ chartSections U T where
  toFun f := f (j.val.app (op U) (1 : chartRing U))
  map_zero' := rfl
  map_add' f g := f.add_apply g _

theorem nativeActualLocalFreeColumn_split
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (U : X.Opens) (x : chartSections U T) :
    nativeActualLocalFreeColumnRead j U (nativeActualLocalFreeColumn p U x) = x := by
  let a : chartRing U := p.val.app (op U) (j.val.app (op U) (1 : chartRing U))
  have ha : a = (1 : chartRing U) := nativeStructureModule_actualSplit_unit T j p split U
  change a • x = x
  exact (congrArg (fun b : chartRing U => b • x) ha).trans (one_smul (chartRing U) x)

theorem nativeActualLocalFreeColumn_reads_mark
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (U : X.Opens) (f : NativeActualEndOnOpen T U) (x : chartSections U T) :
    nativeActualLocalFreeColumn p U (nativeActualLocalFreeColumnRead j U f) x =
      f (evalLinear U T (p ≫ j) x) := by
  let r : chartRing U := p.val.app (op U) x
  let z : chartSections U T := j.val.app (op U) (1 : chartRing U)
  have hj : j.val.app (op U) r = r • z := by
    have he := (j.val.app (op U)).hom.map_smul r (1 : chartRing U)
    change j.val.app (op U) (r * (1 : chartRing U)) = r • z at he
    simpa only [mul_one] using he
  change r • f z = f (j.val.app (op U) r)
  rw [hj, f.map_smul]

#print axioms nativeActualLocalFreeColumn
#print axioms nativeActualLocalFreeColumn_split
#print axioms nativeActualLocalFreeColumn_reads_mark
end HigherReconstruction.D5ActualAffine
end
