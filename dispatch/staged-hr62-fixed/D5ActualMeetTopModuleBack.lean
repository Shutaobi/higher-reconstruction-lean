import D5ActualMeetSectionsInsideOriginalFace

/-! On the top open only, the genuine meet coefficient C_top(T)
has the same original T sections on every open. The inverse uses
the actual inside linear equivalence and its actual naturality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

private def nativeActualMeetTopBackSections (T : X.Modules) :
    (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T).val.presheaf ⟶ T.val.presheaf where
  app V := AddCommGrpCat.ofHom
    (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V.unop le_top T).symm.toLinearMap.toAddMonoidHom
  naturality := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro x
    let C := nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T
    let y : chartSections U.unop C := x
    let eu := nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) U.unop le_top T
    let ev := nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V.unop le_top T
    let h : V.unop ≤ U.unop := leOfHom f.unop
    let p : U ⟶ V := (homOfLE h).op
    have hp : p = f := Subsingleton.elim _ _
    change ev.symm (C.val.presheaf.map f y) = T.val.presheaf.map f (eu.symm y)
    have hn := nativeActualMeetSectionsIncl_natural (⊤ : X.Opens) U.unop V.unop h T (eu.symm y)
    change ev (T.val.presheaf.map p (eu.symm y)) =
      C.val.presheaf.map p (eu (eu.symm y)) at hn
    have here : ev (T.val.presheaf.map f (eu.symm y)) = C.val.presheaf.map f y := by
      simpa only [hp, eu.apply_symm_apply] using hn
    apply ev.injective
    exact (ev.apply_symm_apply (C.val.presheaf.map f y)).trans here.symm

def nativeActualMeetTopBack (T : X.Modules) :
    nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T ⟶ T := by
  refine ⟨PresheafOfModules.homMk (nativeActualMeetTopBackSections T) ?_⟩
  intro V a x
  exact (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V.unop le_top T).symm.map_smul a x

theorem nativeActualMeetTopBack_sections (T : X.Modules) (V : X.Opens)
    (x : chartSections V (nativeActualMeetCoefficientSheaf (⊤ : X.Opens) T)) :
    (nativeActualMeetTopBack T).val.app (op V) x =
      (nativeActualMeetSectionsInsideEquiv (⊤ : X.Opens) V le_top T).symm x := rfl

#print axioms nativeActualMeetTopBack
#print axioms nativeActualMeetTopBack_sections
end HigherReconstruction.D5ActualAffine
end
