import HigherReconstruction.HHBarCharActualAuxiliaryPostDerivedReads
import HigherReconstruction.DiagonalCohomology

/-! Postcomposition by a composite on the native mapping cohomology,
with both maps applied in their literal order. -/
noncomputable section
namespace HigherReconstruction.DiagonalEnriched
open DiagonalRight DiagonalTower DiagonalClasses
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
  {P M N J : ModuleR Q}

theorem actualPost_comp_onH (i : Natural M N) (j : Natural N J)
    (m : ℤ) (z : H (maps P M) m) :
    onH (postLinear P (j.comp i)) m z =
      onH (postLinear P j) m (onH (postLinear P i) m z) := by
  obtain ⟨z,rfl⟩ := (exacts (maps P M) m).mkQ_surjective z
  simp only [onH_cls]
  apply congrArg (cls (maps P J) m)
  apply Subtype.ext
  apply graded_ext
  intro X q t e y
  calc
    _ = (j.atObj X).app t ((i.atObj X).app t (z.val.val X q t ⟨e⟩ y)) :=
      actualPostLinear_eval (j.comp i) m z.val X e y
    _ = (j.atObj X).app t (((postLinear P i).app m z.val).val X q t ⟨e⟩ y) :=
      congrArg ((j.atObj X).app t) (actualPostLinear_eval i m z.val X e y).symm
    _ = _ := (actualPostLinear_eval j m ((postLinear P i).app m z.val) X e y).symm

#print axioms actualPost_comp_onH
end HigherReconstruction.DiagonalEnriched
