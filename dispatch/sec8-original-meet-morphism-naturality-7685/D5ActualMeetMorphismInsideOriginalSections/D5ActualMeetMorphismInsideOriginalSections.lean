import D5ActualMeetSectionsInsideOriginalFace

/-! A morphism of the actual meet coefficient sheaves gives a section
map between the same original modules on each true subopen of the
window. The square uses the real section restrictions on both sides. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {M T : X.Modules} {W V V' : X.Opens}

def nativeActualMeetMorphismInside
    (q : nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W T)
    (h : V ≤ W) : chartSections V M →ₗ[chartRing V] chartSections V T :=
  (nativeActualMeetSectionsInsideEquiv W V h T).symm.toLinearMap.comp
    (((q.val.app (op V)).hom).comp (nativeActualMeetSectionsInsideEquiv W V h M).toLinearMap)

theorem nativeActualMeetMorphismInside_restrict
    (q : nativeActualMeetCoefficientSheaf W M ⟶ nativeActualMeetCoefficientSheaf W T)
    (h : V ≤ W) (h' : V' ≤ V) (x : chartSections V M) :
    nativeActualSectionsRestriction V V' h' T (nativeActualMeetMorphismInside q h x) =
      nativeActualMeetMorphismInside q (h'.trans h)
        (nativeActualSectionsRestriction V V' h' M x) := by
  let A := nativeActualMeetCoefficientSheaf W M
  let B := nativeActualMeetCoefficientSheaf W T
  let eM := nativeActualMeetSectionsInsideEquiv W V h M
  let eT := nativeActualMeetSectionsInsideEquiv W V h T
  let eM' := nativeActualMeetSectionsInsideEquiv W V' (h'.trans h) M
  let eT' := nativeActualMeetSectionsInsideEquiv W V' (h'.trans h) T
  let f : op V ⟶ op V' := (homOfLE h').op
  let τ : A.val.presheaf ⟶ B.val.presheaf :=
    (PresheafOfModules.toPresheaf X.ringCatSheaf.val).map q.val
  have hc (z : chartSections V A) :
      nativeActualSectionsRestriction V V' h' B (q.val.app (op V) z) =
        q.val.app (op V') (nativeActualSectionsRestriction V V' h' A z) := by
    exact (congrArg (fun a : A.val.presheaf.obj (op V) ⟶ B.val.presheaf.obj (op V') => a z)
      (τ.naturality f)).symm
  apply eT'.injective
  change eT' (nativeActualSectionsRestriction V V' h' T
      (eT.symm (q.val.app (op V) (eM x)))) =
    eT' (eT'.symm (q.val.app (op V') (eM' (nativeActualSectionsRestriction V V' h' M x))))
  calc
    _ = nativeActualSectionsRestriction V V' h' B
        (eT (eT.symm (q.val.app (op V) (eM x)))) :=
      nativeActualMeetSectionsIncl_natural W V V' h' T _
    _ = nativeActualSectionsRestriction V V' h' B (q.val.app (op V) (eM x)) :=
      congrArg (fun z : chartSections V B => nativeActualSectionsRestriction V V' h' B z)
        (eT.apply_symm_apply _)
    _ = q.val.app (op V') (nativeActualSectionsRestriction V V' h' A (eM x)) := hc _
    _ = q.val.app (op V') (eM' (nativeActualSectionsRestriction V V' h' M x)) :=
      congrArg (fun z : chartSections V' A => q.val.app (op V') z)
        (nativeActualMeetSectionsIncl_natural W V V' h' M x).symm
    _ = _ := (eT'.apply_symm_apply _).symm

#print axioms nativeActualMeetMorphismInside
#print axioms nativeActualMeetMorphismInside_restrict
end HigherReconstruction.D5ActualAffine
end
