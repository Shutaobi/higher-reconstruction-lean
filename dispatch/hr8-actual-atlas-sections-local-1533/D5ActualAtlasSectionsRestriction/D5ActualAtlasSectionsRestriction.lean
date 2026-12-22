import D5ActualAtlasEval

/-! The original sheaf's restriction as a linear map over the actual source
section ring. The target module action is restricted through precisely the
actual O-section restriction. Pointwise composition stays on the same sheaf. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u

variable {X : Scheme.{u}}

def nativeActualSectionModule (U W : X.Opens) (h : W ≤ U) (T : X.Modules) :
    Module (chartRing U) (chartSections W T) :=
  Module.compHom (chartSections W T) (X.ringCatSheaf.val.map (homOfLE h).op).hom

def nativeActualSectionsRestriction (U W : X.Opens) (h : W ≤ U) (T : X.Modules) :
    letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
    chartSections U T →ₗ[chartRing U] chartSections W T :=
  (T.val.map (homOfLE h).op).hom

theorem nativeActualSectionsRestriction_apply
    (U W : X.Opens) (h : W ≤ U) (T : X.Modules) (x : chartSections U T) :
    nativeActualSectionsRestriction U W h T x = T.val.map (homOfLE h).op x := rfl

theorem nativeActualSectionsRestriction_comp_apply
    (U V W : X.Opens) (hVU : V ≤ U) (hWV : W ≤ V)
    (T : X.Modules) (x : chartSections U T) :
    nativeActualSectionsRestriction U W (hWV.trans hVU) T x =
      nativeActualSectionsRestriction V W hWV T (nativeActualSectionsRestriction U V hVU T x) := by
  simp only [nativeActualSectionsRestriction_apply]
  let i : op U ⟶ op V := (homOfLE hVU).op
  let j : op V ⟶ op W := (homOfLE hWV).op
  have hcomp : (homOfLE (hWV.trans hVU)).op = i ≫ j := Subsingleton.elim _ _
  rw [hcomp]
  exact congrArg (fun f : T.val.presheaf.obj (op U) ⟶ T.val.presheaf.obj (op W) => f x)
    (T.val.presheaf.map_comp i j)

#print axioms nativeActualSectionsRestriction_apply
#print axioms nativeActualSectionsRestriction_comp_apply

end HigherReconstruction.D5ActualAffine
end
