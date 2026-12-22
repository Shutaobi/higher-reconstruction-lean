import D5ActualOriginalCechMeetEndFaceRead
import D5ActualAtlasEndGlueValue

/-! A genuine end on the opens below W gives a morphism of the actual
meet coefficient for W. Its read at every V contained in W is the
original end on Γ(V,T). This is the reverse local realization, before
choosing an affine principal basis. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {W : X.Opens} {T : X.Modules}

namespace AtlasLocalEnd

def meetEnd (P : AtlasLocalEnd T W) :
    nativeActualMeetCoefficientSheaf W T ⟶ nativeActualMeetCoefficientSheaf W T := by
  let C := nativeActualMeetCoefficientSheaf W T
  let F := C.val.presheaf
  let e : F ⟶ F :=
    { app := fun V => AddCommGrpCat.ofHom (P.on (V.unop ⊓ W) inf_le_right).toAddMonoidHom
      naturality := by
        intro U V f
        apply ConcreteCategory.hom_ext
        intro x
        let h : V.unop ⊓ W ≤ U.unop ⊓ W := inf_le_inf_right W f.unop.le
        change P.on (V.unop ⊓ W) inf_le_right (T.val.map (homOfLE h).op x) =
          T.val.map (homOfLE h).op (P.on (U.unop ⊓ W) inf_le_right x)
        exact P.natural (U.unop ⊓ W) (V.unop ⊓ W) h inf_le_right x }
  refine ⟨PresheafOfModules.homMk e ?_⟩
  intro V a x
  let j : V ⟶ op (V.unop ⊓ W) := (homOfLE (inf_le_left : V.unop ⊓ W ≤ V.unop)).op
  let b := (X.ringCatSheaf.val.map j).hom a
  let y : chartSections (V.unop ⊓ W) T := x
  change P.on (V.unop ⊓ W) inf_le_right (b • y) =
    b • P.on (V.unop ⊓ W) inf_le_right y
  exact map_smul (P.on (V.unop ⊓ W) inf_le_right) b y

theorem meetEnd_eval (P : AtlasLocalEnd T W) (V : X.Opens)
    (x : chartSections V (nativeActualMeetCoefficientSheaf W T)) :
    evalLinear V (nativeActualMeetCoefficientSheaf W T) P.meetEnd x =
      (show chartSections V (nativeActualMeetCoefficientSheaf W T) from
        P.on (V ⊓ W) inf_le_right x) :=
  rfl

theorem meetEnd_inside_read (P : AtlasLocalEnd T W) (V : X.Opens) (h : V ≤ W) :
    nativeActualMeetInsideEndRead W V h T P.meetEnd = P.on V h := by
  apply LinearMap.ext
  intro x
  apply (nativeActualMeetSectionsInsideEquiv W V h T).injective
  simp only [nativeActualMeetSectionsInsideEquiv_apply]
  calc
    _ = evalLinear V (nativeActualMeetCoefficientSheaf W T) P.meetEnd
        (nativeActualMeetSectionsIncl W V T x) :=
      nativeActualMeetInsideEndRead_eval W V h T P.meetEnd x
    _ = nativeActualMeetSectionsIncl W V T (P.on V h x) := by
      rw [meetEnd_eval]
      change P.on (V ⊓ W) inf_le_right (T.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op x) =
        T.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op (P.on V h x)
      exact P.natural V (V ⊓ W) inf_le_left h x

#print axioms meetEnd
#print axioms meetEnd_eval
#print axioms meetEnd_inside_read
end AtlasLocalEnd
end HigherReconstruction.D5ActualAffine
end
