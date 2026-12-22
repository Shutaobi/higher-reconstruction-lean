import D5ActualMeetEndModulePresheaf
import D5ActualMeetEndCoverUnique
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! The same original End-module presheaf is a sheaf. Its actual
cover gluing is the checked unique gluing of the genuine meet
endomorphisms, using the literal two restrictions on each overlap. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

theorem nativeActualMeetEndAddPresheaf_isSheaf (T : X.Modules) :
    TopCat.Presheaf.IsSheaf (nativeActualMeetEndAddPresheaf T) := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro I U sf compatible
  let W : X.Opens := ⨆ i, U i
  let inc (i : I) : U i ≤ W := le_iSup U i
  let a (i : I) : End (nativeActualMeetCoefficientSheaf (U i) T) := sf i
  have agree : ∀ i j, nativeActualMeetEndRestrict (U i) (U i ⊓ U j) inf_le_left T (a i) =
      nativeActualMeetEndRestrict (U j) (U i ⊓ U j) inf_le_right T (a j) := by
    intro i j
    exact compatible i j
  change ∃! f : End (nativeActualMeetCoefficientSheaf W T),
    ∀ i, nativeActualMeetEndRestrict W (U i) (inc i) T f = a i
  exact nativeActualMeetEnd_existsUnique_of_coverRestrictions T U W inc le_rfl a agree

def nativeActualMeetEndModuleSheaf (T : X.Modules) : X.Modules :=
  ⟨nativeActualMeetEndModulePresheaf T, nativeActualMeetEndAddPresheaf_isSheaf T⟩

theorem nativeActualMeetEndModuleSheaf_sections (T : X.Modules) (W : X.Opens) :
    (nativeActualMeetEndModuleSheaf T).val.presheaf.obj (op W) =
      AddCommGrpCat.of (End (nativeActualMeetCoefficientSheaf W T)) :=
  rfl

theorem nativeActualMeetEndModuleSheaf_restrict (T : X.Modules)
    {W V : X.Opens} (h : V ≤ W) (f : End (nativeActualMeetCoefficientSheaf W T)) :
    ((nativeActualMeetEndModuleSheaf T).val.presheaf.map (homOfLE h).op f :
      End (nativeActualMeetCoefficientSheaf V T)) =
        nativeActualMeetEndRestrict W V h T f :=
  nativeActualMeetEndModulePresheaf_restrict T h f

#print axioms nativeActualMeetEndAddPresheaf_isSheaf
#print axioms nativeActualMeetEndModuleSheaf
#print axioms nativeActualMeetEndModuleSheaf_sections
#print axioms nativeActualMeetEndModuleSheaf_restrict
end HigherReconstruction.D5ActualAffine
end
