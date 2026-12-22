import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGluedIsoNamedReduction
import HigherReconstruction.HR67SameFActualModuleDirectImageOfIsoHomBijective

/-! The marked comparison with the named reduction has its actual
canonical ordinary unit on the same restricted module LC. The unit
uses the given reduction isomorphism and its inverse, not a choice of
another pullback, and no degree or dualizing-line claim enters. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory NativeActualRelativeSectionUnit
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (C : Scheme.{u}) (j : C ⟶ nativeSameFOriginalClosedFibre f)
  (hC : nativeSameFReducedTestOpenSections C)
  (hj : ∀ {Y : Scheme.{u}}, nativeSameFReducedTestOpenSections Y →
    ∀ g : Y ⟶ nativeSameFOriginalClosedFibre f, ∃! m : Y ⟶ C, m ≫ j = g)
  (LC : C.Modules)

def nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit :
    NativeActualRelativeSectionUnit
      (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).hom
      LC (nativeActualModuleDirectImage
        (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj).inv LC) := by
  let e := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj
  exact fromDirectImageHom (g := e.hom) (M := nativeActualModuleDirectImage e.inv LC)
    (nativeSameFActualModuleDirectImageRoundTrip e LC).hom

theorem nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_hom :
    (nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit f C j hC hj LC).toDirectImageHom =
      (nativeSameFActualModuleDirectImageRoundTrip
        (nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj) LC).hom := by
  let e := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj
  let d : NativeActualRelativeSectionUnit e.hom LC (nativeActualModuleDirectImage e.inv LC) ≃
      (LC ⟶ nativeActualModuleDirectImage e.hom (nativeActualModuleDirectImage e.inv LC)) :=
    actualDirectImageHomEquiv
  exact d.apply_symm_apply (nativeSameFActualModuleDirectImageRoundTrip e LC).hom

theorem nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_isCanonical :
    (nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit f C j hC hj LC).IsCanonicalPullbackUnit := by
  intro P
  let e := nativeSameFOriginalReducedClosedFibreGluedIsoNamedReduction f C j hC hj
  let Q := nativeActualModuleDirectImage e.inv LC
  let a := nativeSameFActualModuleDirectImageRoundTrip e LC
  let θ := nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit f C j hC hj LC
  change Function.Bijective (fun v : Q ⟶ P => θ.postcompose v)
  let d : NativeActualRelativeSectionUnit e.hom LC P ≃
      (LC ⟶ nativeActualModuleDirectImage e.hom P) := actualDirectImageHomEquiv
  let c : (nativeActualModuleDirectImage e.hom Q ⟶ nativeActualModuleDirectImage e.hom P) ≃
      (LC ⟶ nativeActualModuleDirectImage e.hom P) :=
    { toFun := fun w => a.hom ≫ w
      invFun := fun w => a.inv ≫ w
      left_inv := fun w => by
        change a.inv ≫ (a.hom ≫ w) = w
        calc
          _ = (a.inv ≫ a.hom) ≫ w := (Category.assoc a.inv a.hom w).symm
          _ = 𝟙 (nativeActualModuleDirectImage e.hom Q) ≫ w :=
            congrArg (fun t : End (nativeActualModuleDirectImage e.hom Q) => t ≫ w) a.inv_hom_id
          _ = _ := Category.id_comp w
      right_inv := fun w => by
        change a.hom ≫ (a.inv ≫ w) = w
        calc
          _ = (a.hom ≫ a.inv) ≫ w := (Category.assoc a.hom a.inv w).symm
          _ = 𝟙 LC ≫ w := congrArg (fun t : End LC => t ≫ w) a.hom_inv_id
          _ = _ := Category.id_comp w }
  have b : Function.Bijective (fun v : Q ⟶ P => c (nativeSameFActualModuleDirectImageMap e.hom v)) :=
    c.bijective.comp (nativeSameFActualModuleDirectImageMap_ofIso_bijective (M := Q) (N := P) e)
  have hθ : θ.toDirectImageHom = a.hom :=
    nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_hom f C j hC hj LC
  have read (v : Q ⟶ P) :
      d (θ.postcompose v) = c (nativeSameFActualModuleDirectImageMap e.hom v) := by
    change (θ.postcompose v).toDirectImageHom = a.hom ≫ nativeSameFActualModuleDirectImageMap e.hom v
    rw [nativeSameFActualToDirectImageHom_postcompose, hθ]
  constructor
  · intro v w hv
    exact b.1 ((read v).symm.trans ((congrArg d hv).trans (read w)))
  · intro η
    obtain ⟨v, hv⟩ := b.2 (d η)
    exact ⟨v, d.injective ((read v).trans hv)⟩

#print axioms nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_hom
#print axioms nativeSameFOriginalReducedClosedFibreGluedNamedReductionUnit_isCanonical
end HigherReconstruction.D5ActualAffine
end
