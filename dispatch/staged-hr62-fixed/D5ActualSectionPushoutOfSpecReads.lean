import D5ActualOuterRingSquareFromPushout

/-! Transport the actual raw affine ring pushout to the true
section rings of the specified opens, with the same base arrows
and actual g.app map. This consumes exact readbacks, not a chosen
or asserted cartesian diagram on a substitute chart. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

theorem nativeActualSectionPushout_ofSpecReads
    (g : Y ⟶ X) (U : X.Opens)
    (b : B →+* chartRing (⊤ : X.Opens)) (a : A →+* chartRing (⊤ : Y.Opens))
    {R S : CommRingCat.{u}}
    (old : CommRingCat.of B ⟶ R) (new : CommRingCat.of A ⟶ S) (face : R ⟶ S)
    (H : IsPushout (CommRingCat.ofHom (algebraMap B A)) old new face)
    (e₀ : X.presheaf.obj (op U) ≅ R)
    (e₁ : Y.presheaf.obj (op (g ⁻¹ᵁ U)) ≅ S)
    (oldRead : CommRingCat.ofHom (S:=X.presheaf.obj (op U)) (nativeActualOpenBaseScalar b U) ≫ e₀.hom = old)
    (newRead : CommRingCat.ofHom (S:=Y.presheaf.obj (op (g ⁻¹ᵁ U)))
      (nativeActualOpenBaseScalar a (g ⁻¹ᵁ U)) ≫ e₁.hom = new)
    (faceRead : g.app U ≫ e₁.hom = e₀.hom ≫ face) :
    IsPushout
      (CommRingCat.ofHom (algebraMap B A))
      (CommRingCat.ofHom (S:=X.presheaf.obj (op U)) (nativeActualOpenBaseScalar b U))
      (CommRingCat.ofHom (S:=Y.presheaf.obj (op (g ⁻¹ᵁ U))) (nativeActualOpenBaseScalar a (g ⁻¹ᵁ U)))
      (g.app U) := by
  refine H.of_iso (Iso.refl _) (Iso.refl _) e₀.symm e₁.symm ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.id_comp, ← oldRead,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, Iso.refl_hom, Category.id_comp, ← newRead,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [Iso.symm_hom, Iso.symm_hom, ← cancel_mono e₁.hom, Category.assoc, e₁.inv_hom_id,
      Category.comp_id, Category.assoc, faceRead, e₀.inv_hom_id_assoc]

#print axioms nativeActualSectionPushout_ofSpecReads
end HigherReconstruction.D5ActualAffine
end
