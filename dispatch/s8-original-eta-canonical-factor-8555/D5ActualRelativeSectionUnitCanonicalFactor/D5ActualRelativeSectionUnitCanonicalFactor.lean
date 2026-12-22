import D5ActualRelativeSectionUnitCanonicalComposite

/-! Factor a specified relative unit through the actual intermediate
canonical unit by its direct-image universal property. The target
sheaf and the composite arrow do not change. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory

universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {T : Y.Modules} {T' : Z.Modules}

def canonicalLastFactor
    (η : NativeActualRelativeSectionUnit g U T)
    (ξ : NativeActualRelativeSectionUnit (h ≫ g) U T')
    (hη : η.IsCanonicalPullbackUnit) :
    NativeActualRelativeSectionUnit h T T' :=
  actualDirectImageHomEquiv.symm (η.fromCanonical (throughDirectImage ξ) hη)

theorem alongComposite_canonicalLastFactor
    (η : NativeActualRelativeSectionUnit g U T)
    (ξ : NativeActualRelativeSectionUnit (h ≫ g) U T')
    (hη : η.IsCanonicalPullbackUnit) :
    η.alongComposite (η.canonicalLastFactor ξ hη) = ξ := by
  let I : NativeActualRelativeSectionUnit (h ≫ g) U T' ≃
      NativeActualRelativeSectionUnit g U (nativeActualModuleDirectImage h T') :=
    throughDirectImage
  let J : NativeActualRelativeSectionUnit h T T' ≃
      (T ⟶ nativeActualModuleDirectImage h T') :=
    actualDirectImageHomEquiv
  let f : T ⟶ nativeActualModuleDirectImage h T' := η.fromCanonical (I ξ) hη
  let θ : NativeActualRelativeSectionUnit h T T' := η.canonicalLastFactor ξ hη
  have hf : J θ = f := J.apply_symm_apply f
  change η.alongComposite θ = ξ
  apply I.injective
  calc
    I (η.alongComposite θ) = I ((η.alongComposite θ).postcompose (𝟙 T')) :=
      (congrArg I ((η.alongComposite θ).postcompose_id)).symm
    _ = η.postcompose (J (θ.postcompose (𝟙 T'))) :=
      throughDirectImage_composite_postcompose η θ (𝟙 T')
    _ = η.postcompose (J θ) :=
      congrArg (fun z : NativeActualRelativeSectionUnit h T T' => η.postcompose (J z))
        θ.postcompose_id
    _ = η.postcompose f := congrArg (fun k : T ⟶ nativeActualModuleDirectImage h T' => η.postcompose k) hf
    _ = I ξ := η.fromCanonical_reads (I ξ) hη

#print axioms canonicalLastFactor
#print axioms alongComposite_canonicalLastFactor
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
