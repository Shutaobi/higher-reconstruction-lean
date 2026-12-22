import D5ActualAtlasFiniteIntersectionTFiniteProjective
import D5ActualStructureModuleFiniteProjective

/-! The actual structure sheaf has the exact rank-one free frame on
every chosen chart and its subopens. All maps read restriction of 1
as 1; no new structure sheaf is transported from an isomorphic model. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualStructureModule_freeRankOne (U : X.Opens) :
    NativeActualChartFreeRetract (nativeStructureModule X) U (Fin 1) where
  inclusion V _ :=
    { toFun := fun x _ => x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  projection V _ :=
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  split _ _ _ := rfl
  readInclusion _ _ _ _ := rfl
  readProjection _ _ _ := rfl

theorem nativeActualStructureModule_pointwiseSplit (U : X.Opens) :
    NativeActualTPointwiseSplit (nativeStructureModule X) U :=
  fun _ hx => ⟨U, le_rfl, hx, 1, ⟨nativeActualStructureModule_freeRankOne U⟩⟩

#print axioms nativeActualStructureModule_freeRankOne
#print axioms nativeActualStructureModule_pointwiseSplit
end HigherReconstruction.D5ActualAffine
end
