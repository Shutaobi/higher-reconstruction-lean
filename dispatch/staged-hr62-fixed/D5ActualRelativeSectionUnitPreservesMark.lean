import D5ActualRelativeSectionUnitUniversal

/-! The universal comparison between two ordinary pullback models
of the same chosen sheaf preserves any original endomorphism whose
actual unit comparison is supplied. In particular this retains the
original free-vertex projector, rather than rechoosing it. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T U : X.Modules} {M N : Y.Modules}

def precompose (η : NativeActualRelativeSectionUnit g T M) (f : U ⟶ T) :
    NativeActualRelativeSectionUnit g U M where
  nat := (PresheafOfModules.toPresheaf _).map f.val ≫ η.nat
  smul_app W r x := by
    let F : chartSections W U →ₗ[X.presheaf.obj (op W)] chartSections W T := (f.val.app (op W)).hom
    let A : chartRing (g ⁻¹ᵁ W) := (g.app W).hom r
    change η.nat.app (op W) (F (r • x)) = A • η.nat.app (op W) (F x)
    rw [map_smul]
    exact η.smul_app W r (F x)

theorem precompose_postcompose (η : NativeActualRelativeSectionUnit g T M) (f : U ⟶ T) (j : M ⟶ N) :
    (η.precompose f).postcompose j = (η.postcompose j).precompose f := by
  apply eq_of_nat
  ext W x
  rfl

theorem canonicalComparison_intertwines
    (η : NativeActualRelativeSectionUnit g T M) (ξ : NativeActualRelativeSectionUnit g T N)
    (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit)
    (p : T ⟶ T) (m : M ⟶ M) (n : N ⟶ N)
    (hm : η.postcompose m = η.precompose p) (hn : ξ.postcompose n = ξ.precompose p) :
    m ≫ (canonicalComparison η ξ hη hξ).hom = (canonicalComparison η ξ hη hξ).hom ≫ n := by
  apply (hη N).1
  calc
    η.postcompose (m ≫ (canonicalComparison η ξ hη hξ).hom) =
        (η.postcompose m).postcompose (canonicalComparison η ξ hη hξ).hom :=
      postcompose_comp _ _ _
    _ = (η.precompose p).postcompose (canonicalComparison η ξ hη hξ).hom := congrArg _ hm
    _ = (η.postcompose (canonicalComparison η ξ hη hξ).hom).precompose p :=
      precompose_postcompose _ _ _
    _ = ξ.precompose p := congrArg (fun z => z.precompose p) (canonicalComparison_hom_reads _ _ _ _)
    _ = (η.postcompose (canonicalComparison η ξ hη hξ).hom).postcompose n := by
      rw [canonicalComparison_hom_reads, hn]
    _ = η.postcompose ((canonicalComparison η ξ hη hξ).hom ≫ n) :=
      (postcompose_comp _ _ _).symm

#print axioms precompose
#print axioms precompose_postcompose
#print axioms canonicalComparison_intertwines
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
