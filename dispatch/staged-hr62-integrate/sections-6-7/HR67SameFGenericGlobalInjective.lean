import HigherReconstruction.HR67SameFGenericAffineRead
import D5ActualModuleSectionsGluing

/-! A genuine integral affine cover detects injectivity of pullback along
the given fraction point. All local maps are required to be the actual
chart factorizations of that point. Chart injectivity comes from the
nonempty principal-open tests; the final step is sheaf separation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v

variable {X : Scheme.{u}}

theorem nativeSameFAffineOpenAppTop_detects_actualRestriction
    (U : X.Opens) {A : CommRingCat.{u}} (e : Spec A ≅ (U : Scheme))
    {s t : NativeSameFGlobalSectionRing X}
    (h : (e.hom ≫ U.ι).appTop.hom s = (e.hom ≫ U.ι).appTop.hom t) :
    nativeActualSectionsRestriction ⊤ U le_top (nativeStructureModule X) s =
      nativeActualSectionsRestriction ⊤ U le_top (nativeStructureModule X) t := by
  let j : Spec A ⟶ X := e.hom ≫ U.ι
  have fac : e.inv ≫ j = U.ι := by simp only [j, Iso.inv_hom_id_assoc]
  have comp : j.appTop ≫ e.inv.appTop = U.ι.appTop :=
    (Scheme.comp_appTop e.inv j).symm.trans
      (congrArg (fun k : (U : Scheme) ⟶ X => k.appTop) fac)
  have ht : U.ι.appTop.hom s = U.ι.appTop.hom t := by
    rw [← comp]
    exact congrArg e.inv.appTop.hom h
  let EqRead (V : X.Opens) : Prop :=
    (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom s =
      (X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom t
  have hImage : EqRead (U.ι ''ᵁ (⊤ : (U : Scheme).Opens)) := by
    rw [Scheme.Opens.ι_appTop] at ht
    exact ht
  have hOpen : EqRead U := U.ι_image_top ▸ hImage
  exact hOpen

variable {R : CommRingCat.{u}} [IsDomain R]
variable {I : Type v}

theorem nativeSameFGenericAppTop_injective_on_actualIntegralAffineCover
    (η : Spec (NativeSameFFractionRing R) ⟶ X)
    (meet : ∀ B : X.Opens, Set.Nonempty B.1 → Set.range η.base ⊆ B.1)
    (U : I → X.Opens) (A : I → CommRingCat.{u}) (domains : ∀ i, IsDomain (A i))
    (e : ∀ i, Spec (A i) ≅ (U i : Scheme)) (cover : (⨆ i, U i) = ⊤)
    (read : ∀ i, A i ⟶ NativeSameFFractionRing R)
    (same : ∀ i, Spec.map (read i) ≫ (e i).hom ≫ (U i).ι = η) :
    Function.Injective η.appTop.hom := by
  intro s t h
  refine nativeActualModuleSections_eq_of_restrictions (nativeStructureModule X) U ⊤
    (fun _ => le_top) (le_of_eq cover.symm) s t ?_
  intro i
  let j : Spec (A i) ⟶ X := (e i).hom ≫ (U i).ι
  letI : IsDomain (A i) := domains i
  letI : IsOpenImmersion j := by
    dsimp [j]
    infer_instance
  have read_inj : Function.Injective (read i).hom :=
    nativeSameFGenericAffineRingRead_injective η meet j (read i) (same i)
  have app_inj := nativeSameFSpecMapAppTop_injective (read i) read_inj
  apply nativeSameFAffineOpenAppTop_detects_actualRestriction (U i) (e i)
  apply app_inj
  have fac : j.appTop ≫ (Spec.map (read i)).appTop = η.appTop :=
    (Scheme.comp_appTop (Spec.map (read i)) j).symm.trans
      (congrArg (fun k : Spec (NativeSameFFractionRing R) ⟶ X => k.appTop) (same i))
  change (j.appTop ≫ (Spec.map (read i)).appTop).hom s =
    (j.appTop ≫ (Spec.map (read i)).appTop).hom t
  rwa [fac]

#print axioms nativeSameFAffineOpenAppTop_detects_actualRestriction
#print axioms nativeSameFGenericAppTop_injective_on_actualIntegralAffineCover
end HigherReconstruction.D5ActualAffine
end
