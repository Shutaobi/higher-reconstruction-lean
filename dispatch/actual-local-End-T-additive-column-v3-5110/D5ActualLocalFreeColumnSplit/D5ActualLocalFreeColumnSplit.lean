import D5ActualSectionsEndFaceComposition
import D5ActualStructureModuleUnitNormalization
import Mathlib.Algebra.Module.LinearMap.End

/-! The same marked split of the structure module gives the actual T
column on every Zariski open, not just on global sections. These are
additive maps on the same section-End slots as the actual Cech complex. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {T : X.Modules}

def nativeActualLocalFreeColumn (p : T ⟶ nativeStructureModule X) (U : X.Opens) :
    chartSections U T →+ NativeActualEndOnOpen T U where
  toFun x := LinearMap.smulRight (p.val.app (op U)).hom x
  map_zero' := LinearMap.smulRight_zero (p.val.app (op U)).hom
  map_add' x z := LinearMap.ext fun y =>
    smul_add (p.val.app (op U) y : chartRing U) x z

def nativeActualLocalFreeColumnRead (j : nativeStructureModule X ⟶ T) (U : X.Opens) :
    NativeActualEndOnOpen T U →+ chartSections U T where
  toFun f := f (j.val.app (op U) (1 : chartRing U))
  map_zero' := rfl
  map_add' f g := f.add_apply g _

theorem nativeActualLocalFreeColumn_split
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (U : X.Opens) (x : chartSections U T) :
    nativeActualLocalFreeColumnRead j U (nativeActualLocalFreeColumn p U x) = x := by
  change (p.val.app (op U) (j.val.app (op U) (1 : chartRing U)) : chartRing U) • x = x
  rw [nativeStructureModule_actualSplit_unit T j p split U, one_smul]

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
