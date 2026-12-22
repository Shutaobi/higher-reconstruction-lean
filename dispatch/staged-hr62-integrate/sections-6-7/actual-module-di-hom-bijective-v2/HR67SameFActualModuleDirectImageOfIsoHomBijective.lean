import HigherReconstruction.HR67SameFActualModuleDirectImageRoundTrip

/-! Direct image on the original section modules is bijective on Hom
along a given scheme isomorphism. Naturality of the two actual round
trips suffices; no triangle identity is needed or assumed. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} (e : Y ≅ X) {M N : Y.Modules}

theorem nativeSameFActualModuleDirectImageMap_ofIso_injective :
    Function.Injective (fun v : M ⟶ N => nativeSameFActualModuleDirectImageMap e.hom v) := by
  intro v w h
  let bM := nativeSameFActualModuleDirectImageRoundTrip e.symm M
  let bN := nativeSameFActualModuleDirectImageRoundTrip e.symm N
  have h' : v ≫ bN.hom = w ≫ bN.hom := by
    calc
      _ = bM.hom ≫ nativeSameFActualModuleDirectImageMap e.inv
          (nativeSameFActualModuleDirectImageMap e.hom v) :=
        nativeSameFActualModuleDirectImageRoundTrip_naturality e.symm v
      _ = bM.hom ≫ nativeSameFActualModuleDirectImageMap e.inv
          (nativeSameFActualModuleDirectImageMap e.hom w) :=
        congrArg (fun z : nativeActualModuleDirectImage e.hom M ⟶
            nativeActualModuleDirectImage e.hom N =>
          bM.hom ≫ nativeSameFActualModuleDirectImageMap e.inv z) h
      _ = _ := (nativeSameFActualModuleDirectImageRoundTrip_naturality e.symm w).symm
  have h'' := congrArg (fun z : M ⟶
      nativeActualModuleDirectImage e.inv (nativeActualModuleDirectImage e.hom N) =>
    z ≫ bN.inv) h'
  simpa only [Category.assoc, bN.hom_inv_id, Category.comp_id] using h''

theorem nativeSameFActualModuleDirectImageMap_ofIso_bijective :
    Function.Bijective (fun v : M ⟶ N => nativeSameFActualModuleDirectImageMap e.hom v) := by
  refine ⟨nativeSameFActualModuleDirectImageMap_ofIso_injective (M := M) (N := N) e, ?_⟩
  intro w
  let bM := nativeSameFActualModuleDirectImageRoundTrip e.symm M
  let bN := nativeSameFActualModuleDirectImageRoundTrip e.symm N
  let Hw := nativeSameFActualModuleDirectImageMap e.inv w
  let v : M ⟶ N := (bM.hom ≫ Hw) ≫ bN.inv
  refine ⟨v, ?_⟩
  apply nativeSameFActualModuleDirectImageMap_ofIso_injective
    (M := nativeActualModuleDirectImage e.hom M)
    (N := nativeActualModuleDirectImage e.hom N) e.symm
  let z := nativeSameFActualModuleDirectImageMap e.inv
    (nativeSameFActualModuleDirectImageMap e.hom v)
  change z = Hw
  have h : bM.hom ≫ z = bM.hom ≫ Hw := by
    calc
      _ = v ≫ bN.hom := (nativeSameFActualModuleDirectImageRoundTrip_naturality e.symm v).symm
      _ = (bM.hom ≫ Hw) ≫ (bN.inv ≫ bN.hom) :=
        Category.assoc (bM.hom ≫ Hw) bN.inv bN.hom
      _ = (bM.hom ≫ Hw) ≫ 𝟙 (nativeActualModuleDirectImage e.inv (nativeActualModuleDirectImage e.hom N)) :=
        congrArg (fun t : End (nativeActualModuleDirectImage e.inv (nativeActualModuleDirectImage e.hom N)) =>
          (bM.hom ≫ Hw) ≫ t) bN.inv_hom_id
      _ = _ := Category.comp_id (bM.hom ≫ Hw)
  have h' := congrArg (fun t : M ⟶
      nativeActualModuleDirectImage e.inv (nativeActualModuleDirectImage e.hom N) =>
    bM.inv ≫ t) h
  simpa only [← Category.assoc, bM.inv_hom_id, Category.id_comp] using h'

#print axioms nativeSameFActualModuleDirectImageMap_ofIso_injective
#print axioms nativeSameFActualModuleDirectImageMap_ofIso_bijective
end HigherReconstruction.D5ActualAffine
end
