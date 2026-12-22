import HigherReconstruction.HR67SameFFiniteStructureCechBaseSheafAugmentation

noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u

/-- The #9619 projected section and the #9115 O-valued section, after the
specified sheaf mark, agree on their actual common singleton refinement.
The second route first applies the mark on the old open. -/
theorem originalCommonCover_markRead78 {X : Scheme.{u}} [CompactSpace X]
    {R : CommRingCat.{u}} (f : X ⟶ Spec R) {m : ℕ}
    (U : Fin m → X.Opens) (j : Intersection m 0)
    (v : Intersection (nativeSameFFiniteAffineSize X) 0)
    {T : X.Modules} (s : nativeStructureModule X ⟶ T) (b : chartRing (⊤ : (Spec R).Opens)) :
    let A := nativeActualCechZeroOpen U j
    let V := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) v
    let D := A ⊓ V
    let F := nativeSameFActualModuleDirectImageFunctor f
    let ξ := ((F.map (nativeSameFFiniteStructureCechSheafProj X 0 v)).val.app (op ⊤)).hom
      (((nativeSameFFiniteStructureCechBaseSheafAugmentation f).val.app (op ⊤)).hom b)
    T.val.map (homOfLE (show D ≤ A from inf_le_left)).op
      ((s.val.app (op A)).hom
        ((X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op).hom (f.appTop.hom b))) =
    (s.val.app (op D)).hom (D.topIso.hom.hom
      ((X.homOfLE (show D ≤ V from inf_le_right)).appTop.hom ξ)) := by
  let A := nativeActualCechZeroOpen U j
  let V := nativeActualCechZeroOpen (nativeSameFFiniteAffineOpen X) v
  let D := A ⊓ V
  let hA : D ≤ A := inf_le_left
  let hV : D ≤ V := inf_le_right
  let z := f.appTop.hom b
  dsimp only
  rw [nativeSameFFiniteStructureCechBaseSheafAugmentation_proj_app f v ⊤ b]
  have hg : X.homOfLE hV ≫ V.ι ≫ f = D.ι ≫ f := by
    rw [Scheme.homOfLE_ι_assoc]
  have ht : D.ι.appTop ≫ D.topIso.hom =
      X.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op := by
    change X.presheaf.map _ ≫ X.presheaf.map _ = X.presheaf.map _
    exact (X.presheaf.map_comp _ _).symm.trans
      (congrArg (fun g : op (⊤ : X.Opens) ⟶ op D => X.presheaf.map g)
        (Subsingleton.elim _ _))
  have hres : X.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op ≫
      X.presheaf.map (homOfLE hA).op = D.ι.appTop ≫ D.topIso.hom := by
    exact (X.presheaf.map_comp _ _).symm.trans
      ((congrArg (fun g : op (⊤ : X.Opens) ⟶ op D => X.presheaf.map g)
        (Subsingleton.elim _ _)).trans ht.symm)
  refine (PresheafOfModules.naturality_apply s.val (homOfLE hA).op _).symm.trans ?_
  apply congrArg (fun x : chartSections D (nativeStructureModule X) => (s.val.app (op D)).hom x)
  exact (congrArg (fun g : Γ(X, ⊤) ⟶ Γ(X, D) => g.hom z) hres).trans
    (congrArg (fun g : D.toScheme ⟶ Spec R => D.topIso.hom.hom (g.appTop.hom b)) hg).symm

#print axioms originalCommonCover_markRead78
end HigherReconstruction.D5ActualAffine
end
