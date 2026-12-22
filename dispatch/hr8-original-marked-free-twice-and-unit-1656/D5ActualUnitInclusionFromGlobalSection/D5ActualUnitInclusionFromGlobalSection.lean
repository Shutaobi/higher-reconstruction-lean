import D5ActualMarkedUnitSplitSheafReadback

/-! A proposed original structure-unit section determines the literal
arrow O → T on the same sheaf. Checking the paired projection on that
one global unit is enough for its actual retraction equation, rather
than selecting an independent trivial summand on a later chart. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}}

def nativeActualGlobalSection (T : X.Modules) (x : chartSections (⊤ : X.Opens) T) : T.sections :=
  T.val.sectionsMk (fun W => nativeActualSectionsRestriction (⊤ : X.Opens) (unop W) le_top T x)
    (by
      intro U V f
      have hf : (homOfLE (show unop V ≤ unop U from f.unop.le)).op = f :=
        Subsingleton.elim _ _
      have h := nativeActualSectionsRestriction_comp_apply (⊤ : X.Opens) (unop U) (unop V)
        le_top f.unop.le T x
      simp only [nativeActualSectionsRestriction_apply, hf] at h
      exact h.symm)

def nativeActualUnitInclusionOfSection (T : X.Modules) (x : chartSections (⊤ : X.Opens) T) :
    nativeStructureModule X ⟶ T :=
  (SheafOfModules.unitHomEquiv T).symm (nativeActualGlobalSection T x)

theorem nativeActualUnitInclusionOfSection_reads
    (T : X.Modules) (x : chartSections (⊤ : X.Opens) T) (U : X.Opens) :
    (nativeActualUnitInclusionOfSection T x).val.app (op U) (1 : chartRing U) =
      nativeActualSectionsRestriction (⊤ : X.Opens) U le_top T x := by
  have h := congrArg (fun s : T.sections => s.val (op U))
    ((SheafOfModules.unitHomEquiv T).apply_symm_apply (nativeActualGlobalSection T x))
  exact h

theorem nativeActualUnitArrow_eq_of_globalUnit
    (T : X.Modules) (j k : nativeStructureModule X ⟶ T)
    (same : j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens)) =
      k.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) :
    j = k := by
  apply (SheafOfModules.unitHomEquiv T).injective
  apply PresheafOfModules.sections_ext
  intro W'
  let W : X.Opens := unop W'
  change j.val.app (op W) (1 : chartRing W) = k.val.app (op W) (1 : chartRing W)
  calc
    _ = nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T
      (j.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) :=
      (originalUnitInclusion_restrict j ⊤ W le_top).symm
    _ = nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T
      (k.val.app (op (⊤ : X.Opens)) (1 : chartRing (⊤ : X.Opens))) :=
      congrArg (nativeActualSectionsRestriction (⊤ : X.Opens) W le_top T) same
    _ = _ := originalUnitInclusion_restrict k ⊤ W le_top

theorem nativeActualUnitInclusionOfSection_retract
    (T : X.Modules) (x : chartSections (⊤ : X.Opens) T)
    (p : T ⟶ nativeStructureModule X)
    (hp : p.val.app (op (⊤ : X.Opens)) x = (1 : chartRing (⊤ : X.Opens))) :
    nativeActualUnitInclusionOfSection T x ≫ p = 𝟙 (nativeStructureModule X) := by
  apply nativeActualUnitArrow_eq_of_globalUnit (nativeStructureModule X)
  have topId : nativeActualSectionsRestriction (⊤ : X.Opens) ⊤ le_top T x = x := by
    change T.val.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op x = x
    have h : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 (op (⊤ : X.Opens)) :=
      Subsingleton.elim _ _
    simp only [h, T.val.presheaf.map_id, ConcreteCategory.id_apply]
  change p.val.app (op (⊤ : X.Opens))
    ((nativeActualUnitInclusionOfSection T x).val.app (op (⊤ : X.Opens))
      (1 : chartRing (⊤ : X.Opens))) = _
  rw [nativeActualUnitInclusionOfSection_reads, topId]
  exact hp

#print axioms nativeActualUnitInclusionOfSection_reads
#print axioms nativeActualUnitArrow_eq_of_globalUnit
#print axioms nativeActualUnitInclusionOfSection_retract

end HigherReconstruction.D5ActualAffine
end
