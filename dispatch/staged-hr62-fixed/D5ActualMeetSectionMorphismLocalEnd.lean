import D5ActualAtlasLocalEndMeetLift

/-! An actual sheaf morphism T → C_W(T) has an actual endomorphism
read on every V ≤ W. The inside section equivalence is the
existing one, so the local endomorphisms restrict naturally. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}} (W : X.Opens) (T : X.Modules)

def nativeActualMeetSectionMorphismInside (V : X.Opens) (h : V ≤ W)
    (f : T ⟶ nativeActualMeetCoefficientSheaf W T) : NativeActualEndOnOpen T V :=
  (nativeActualMeetSectionsInsideEquiv W V h T).symm.toLinearMap.comp (f.val.app (op V)).hom

theorem nativeActualMeetSectionMorphismInside_read (V : X.Opens) (h : V ≤ W)
    (f : T ⟶ nativeActualMeetCoefficientSheaf W T) (x : chartSections V T) :
    nativeActualMeetSectionsIncl W V T (nativeActualMeetSectionMorphismInside W T V h f x) =
      f.val.app (op V) x :=
  (nativeActualMeetSectionsInsideEquiv W V h T).apply_symm_apply (f.val.app (op V) x)

def nativeActualMeetSectionMorphismLocalEnd (f : T ⟶ nativeActualMeetCoefficientSheaf W T) :
    AtlasLocalEnd T W where
  on V h := nativeActualMeetSectionMorphismInside W T V h f
  natural U V h hU x := by
    let C := nativeActualMeetCoefficientSheaf W T
    let r := nativeActualSectionsRestriction U V h T
    let s := nativeActualSectionsRestriction U V h C
    let a := nativeActualMeetSectionMorphismInside W T U hU f
    let b := nativeActualMeetSectionMorphismInside W T V (h.trans hU) f
    change b (r x) = r (a x)
    apply (nativeActualMeetSectionsInsideEquiv W V (h.trans hU) T).injective
    simp only [nativeActualMeetSectionsInsideEquiv_apply]
    calc
      _ = f.val.app (op V) (r x) :=
        nativeActualMeetSectionMorphismInside_read W T V (h.trans hU) f (r x)
      _ = s (f.val.app (op U) x) := PresheafOfModules.naturality_apply f.val (homOfLE h).op x
      _ = s (nativeActualMeetSectionsIncl W U T (a x)) :=
        congrArg (fun y : chartSections U C => s y)
          (nativeActualMeetSectionMorphismInside_read W T U hU f x).symm
      _ = _ := (nativeActualMeetSectionsIncl_natural W U V h T (a x)).symm

#print axioms nativeActualMeetSectionMorphismInside
#print axioms nativeActualMeetSectionMorphismInside_read
#print axioms nativeActualMeetSectionMorphismLocalEnd
end HigherReconstruction.D5ActualAffine
end
