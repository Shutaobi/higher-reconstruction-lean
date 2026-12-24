import HigherReconstruction.PaperJoins.Sec081D5OriginalStructuralSheafSelectedRead
import HigherReconstruction.D5GeoCompletedChartEndomorphism

/-! A marked endomorphism of the actual tautological sheaf, restricted using
the *installed* geometric augmentation.  The two splitting maps below are
the image maps of that endomorphism, never a separately stipulated marking. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite GenericDoubleRoot Singular Cech
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

/-- The image of the actual projector is a split, with these image maps. -/
theorem originalTautologicalImageSplit81 {X : Scheme.{u}} {U : X.Modules}
    (e : CategoryTheory.End U) (he : e * e = e) :
    image.ι e.asHom ≫ factorThruImage e.asHom = 𝟙 (image e.asHom) := by
  apply (cancel_epi (factorThruImage e.asHom)).mp
  apply (cancel_mono (image.ι e.asHom)).mp
  calc
    (factorThruImage e.asHom ≫ (image.ι e.asHom ≫ factorThruImage e.asHom)) ≫ image.ι e.asHom =
        (factorThruImage e.asHom ≫ image.ι e.asHom) ≫
          (factorThruImage e.asHom ≫ image.ι e.asHom) := by simp only [Category.assoc]
    _ = e.asHom ≫ e.asHom := by rw [image.fac]
    _ = e.asHom := he
    _ = (factorThruImage e.asHom ≫ 𝟙 _) ≫ image.ι e.asHom := by
      rw [Category.comp_id, image.fac]

variable {K : Type u} [Field K] {X : Scheme.{u}}
  (p : X ⟶ Spec (CommRingCat.of (Ambient K))) (U : X.Modules)

private abbrev originalImageOpen81 {m : ℕ} (V : Fin m → X.Opens) (I : Cech.Intersection m 0) :
    X.Opensᵒᵖ := op (I.val.inf V)

/-- The actual Čech singleton read, transported by the *canonical* projective
End base-change on this open, is the composite of the actual two image maps.
For e = δ(T.E (some (1 : Moment.V))) this is the local mark₁ equality; none
gives the free mark.  No algebra equivalence, frame, or marked Eq is an input. -/
theorem originalTautologicalImageMarkOnChart81 {m : ℕ} (V : Fin m → X.Opens)
    (I : Cech.Intersection m 0) (e : CategoryTheory.End U) (S : Type u) [CommRing S]
    [Algebra (X.presheaf.obj (originalImageOpen81 V I)) S]
    [Module.Finite (X.presheaf.obj (originalImageOpen81 V I)) (U.val.obj (originalImageOpen81 V I))]
    [Module.Projective (X.presheaf.obj (originalImageOpen81 V I)) (U.val.obj (originalImageOpen81 V I))] :
    projectiveEnd (X.presheaf.obj (originalImageOpen81 V I)) S (U.val.obj (originalImageOpen81 V I))
      ((1 : S) ⊗ₜ[(X.presheaf.obj (originalImageOpen81 V I))]
        (originalPhysicalSurfaceAugment22 p U V e I).asHom.hom) =
    (((image.ι e.asHom).val.app (originalImageOpen81 V I)).hom.baseChange S).comp
      (((factorThruImage e.asHom).val.app (originalImageOpen81 V I)).hom.baseChange S) := by
  rw [projectiveEnd_original]
  let W := originalImageOpen81 V I
  have fac :
      (originalPhysicalSurfaceAugment22 p U V e I).asHom.hom =
        ((image.ι e.asHom).val.app W).hom.comp ((factorThruImage e.asHom).val.app W).hom :=
    (congrArg (fun f : U ⟶ U => (f.val.app W).hom) (image.fac e.asHom)).symm
  rw [fac, LinearMap.baseChange_comp]

#print axioms originalTautologicalImageSplit81
#print axioms originalTautologicalImageMarkOnChart81
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
end
