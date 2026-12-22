import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads
import HigherReconstruction.DiagonalCohomology

/-! Composition and post/pre interchange for the actual native mapping
classes. No resolution comparison is assumed in these equalities. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched

open DiagonalRight DiagonalTower DiagonalClasses
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {P M N J : ModuleR Q}

theorem actualBefore_comp_onH (i : Natural P M) (j : Natural M N)
    (m : ℤ) (z : H (maps N J) m) :
    onH (before i J) m (onH (before j J) m z) =
      onH (before (j.comp i) J) m z := by
  obtain ⟨z,rfl⟩ := (exacts (maps N J) m).mkQ_surjective z
  rfl

theorem actualPost_before_onH (i : Natural P M) (f : Natural N J)
    (m : ℤ) (z : H (maps M N) m) :
    onH (postLinear P f) m (onH (before i N) m z) =
      onH (before i J) m (onH (postLinear M f) m z) := by
  obtain ⟨z,rfl⟩ := (exacts (maps M N) m).mkQ_surjective z
  simp only [onH_cls]
  apply congrArg (cls (maps P J) m)
  apply Subtype.ext
  apply graded_ext
  intro X q t e y
  calc
    _ = (f.atObj X).app t (((before i N).app m z.val).val X q t ⟨e⟩ y) :=
      actualPostLinear_eval f m ((before i N).app m z.val) X e y
    _ = (f.atObj X).app t (z.val.val X q t ⟨e⟩ ((i.atObj X).app q y)) :=
      congrArg ((f.atObj X).app t) (before_apply i N m z.val X e y)
    _ = ((postLinear M f).app m z.val).val X q t ⟨e⟩ ((i.atObj X).app q y) :=
      (actualPostLinear_eval f m z.val X e ((i.atObj X).app q y)).symm
    _ = _ := (before_apply i J m ((postLinear M f).app m z.val) X e y).symm

#print axioms actualBefore_comp_onH
#print axioms actualPost_before_onH
end HigherReconstruction.DiagonalEnriched
