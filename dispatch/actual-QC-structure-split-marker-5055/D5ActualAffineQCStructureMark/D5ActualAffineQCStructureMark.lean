import D5ActualSchemeAffineQCFullSubcategory
import D5ActualStructureModuleRankOnePointwise

/-! The actual free summand and its already chosen two maps belong to the
QC source as well. Restricting the degree-zero source loses neither the
literal sheaf nor the marked split. No statement about the derived
category or a new End comparison is made. -/

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}}

def nativeActualQCStructureModule (X : Scheme.{u}) : NativeActualQCModules X :=
  ⟨nativeStructureModule X,
    nativeActualAffineQC_of_pointwiseSplit (nativeActualStructureModule_pointwiseSplit (X := X) ⊤)⟩

abbrev nativeActualQCMarkIncl {T : NativeActualQCModules X}
    (j : nativeStructureModule X ⟶ T.obj) : nativeActualQCStructureModule X ⟶ T := j

abbrev nativeActualQCMarkProj {T : NativeActualQCModules X}
    (p : T.obj ⟶ nativeStructureModule X) : T ⟶ nativeActualQCStructureModule X := p

theorem nativeActualQCMark_split {T : NativeActualQCModules X}
    (j : nativeStructureModule X ⟶ T.obj) (p : T.obj ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    nativeActualQCMarkIncl (T := T) j ≫ nativeActualQCMarkProj (T := T) p =
      𝟙 (nativeActualQCStructureModule X) :=
  split

theorem nativeActualQCMark_end_reads {T : NativeActualQCModules X}
    (j : nativeStructureModule X ⟶ T.obj) (p : T.obj ⟶ nativeStructureModule X) :
    (nativeActualAffineQC X).ι.map
      (nativeActualQCMarkProj (T := T) p ≫ nativeActualQCMarkIncl (T := T) j) = p ≫ j :=
  rfl

theorem nativeActualQCMark_eval_split
    {D : Type*} [Category D] (F : NativeActualQCModules X ⥤ D)
    {T : NativeActualQCModules X}
    (j : nativeStructureModule X ⟶ T.obj) (p : T.obj ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) :
    F.map (nativeActualQCMarkIncl (T := T) j) ≫ F.map (nativeActualQCMarkProj (T := T) p) =
      𝟙 (F.obj (nativeActualQCStructureModule X)) := by
  rw [← F.map_comp, nativeActualQCMark_split j p split, F.map_id]

#print axioms nativeActualQCStructureModule
#print axioms nativeActualQCMark_split
#print axioms nativeActualQCMark_end_reads
#print axioms nativeActualQCMark_eval_split
end HigherReconstruction.D5ActualAffine
end
