import D5ActualMeetEndValueAtRestrictedSectionNaturality
import D5ActualMeetEndModuleSheaf
import D5ActualMeetEndOpenModule
import D5ActualMeetInsideEndReadRingHom

/-! Evaluate the genuine End sheaf at one fixed global section of
the same bundle. The local read uses its actual restrictions and
its actual O(W)-action. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} (T : X.Modules)
variable (z : chartSections (⊤ : X.Opens) T)

def nativeActualMeetEndValueAtGlobalSectionLinear (W : X.Opens) :
    chartSections W (nativeActualMeetEndModuleSheaf T) →ₗ[chartRing W] chartSections W T := by
  let A := nativeActualMeetEndValueAtRestrictedSection ⊤ W le_top T z
  exact
    { toFun := fun f => A f
      map_add' := A.map_add
      map_smul' := by
        intro a f
        let x := nativeActualSectionsRestriction ⊤ W le_top T z
        have hr : nativeActualOpenRingRestriction W W le_rfl a = a := by
          let k : op W ⟶ op W := (homOfLE (le_rfl : W ≤ W)).op
          have hk : k = 𝟙 (op W) := Subsingleton.elim _ _
          change (X.presheaf.map k).hom a = a
          rw [hk, X.presheaf.map_id]
        let E := nativeActualMeetInsideEndReadRingHom W W le_rfl T
        let s := nativeActualMeetEndOpenScalar W T a
        let Q := nativeActualMeetEndOnOpenScalar W T
        have read : E s = Q a :=
          (nativeActualMeetEndOpenScalar_insideRead W W le_rfl T a).trans (congrArg Q hr)
        change E (s * f) x = a • E f x
        calc
          _ = (E s * E f) x :=
            congrArg (fun g : NativeActualEndOnOpen T W => g x) (E.map_mul s f)
          _ = (Q a * E f) x :=
            congrArg (fun g : NativeActualEndOnOpen T W => (g * E f) x) read
          _ = _ := rfl }

def nativeActualMeetEndValueAtGlobalSectionMorph : nativeActualMeetEndModuleSheaf T ⟶ T := by
  let E := nativeActualMeetEndModuleSheaf T
  let η : E.val.presheaf ⟶ T.val.presheaf :=
    { app := fun W => AddCommGrpCat.ofHom
        (nativeActualMeetEndValueAtGlobalSectionLinear T z W.unop).toAddMonoidHom
      naturality := by
        intro V W f
        apply ConcreteCategory.hom_ext
        intro a
        let h : W.unop ≤ V.unop := leOfHom f.unop
        have hf : f = (homOfLE h).op := Subsingleton.elim _ _
        rw [hf]
        exact (nativeActualMeetEndValueAtRestrictedSection_natural ⊤ V.unop W.unop le_top h T z a).symm }
  refine ⟨PresheafOfModules.homMk η ?_⟩
  intro W r a
  exact map_smul (nativeActualMeetEndValueAtGlobalSectionLinear T z W.unop) r a

theorem nativeActualMeetEndValueAtGlobalSectionMorph_sections (W : X.Opens)
    (f : chartSections W (nativeActualMeetEndModuleSheaf T)) :
    (nativeActualMeetEndValueAtGlobalSectionMorph T z).val.app (op W) f =
      nativeActualMeetInsideEndRead W W le_rfl T f (nativeActualSectionsRestriction ⊤ W le_top T z) :=
  rfl

#print axioms nativeActualMeetEndValueAtGlobalSectionMorph
#print axioms nativeActualMeetEndValueAtGlobalSectionMorph_sections
end HigherReconstruction.D5ActualAffine
end
