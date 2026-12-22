import D5ActualRelativeSectionUnitPostcompose

/-! Represent the ordinary ringed-space pullback universal property
on the actual unit. Two given pullbacks of the same chosen sheaf,
having this property, have a unique comparison reading their units.
No existence of a pullback or affine base-change theorem is assumed
implicitly by this uniqueness statement. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {T : X.Modules} {M N : Y.Modules}

def IsCanonicalPullbackUnit (η : NativeActualRelativeSectionUnit g T M) : Prop :=
  ∀ P : Y.Modules, Function.Bijective (fun f : M ⟶ P => η.postcompose f)

variable (η : NativeActualRelativeSectionUnit g T M) (ξ : NativeActualRelativeSectionUnit g T N)

def fromCanonical (hη : η.IsCanonicalPullbackUnit) : M ⟶ N :=
  Classical.choose ((hη N).2 ξ)

theorem fromCanonical_reads (hη : η.IsCanonicalPullbackUnit) :
    η.postcompose (fromCanonical η ξ hη) = ξ :=
  Classical.choose_spec ((hη N).2 ξ)

def canonicalComparison (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit) :
    M ≅ N where
  hom := fromCanonical η ξ hη
  inv := fromCanonical ξ η hξ
  hom_inv_id := by
    apply (hη M).1
    change η.postcompose (fromCanonical η ξ hη ≫ fromCanonical ξ η hξ) = η.postcompose (𝟙 M)
    rw [postcompose_comp, fromCanonical_reads, fromCanonical_reads, postcompose_id]
  inv_hom_id := by
    apply (hξ N).1
    change ξ.postcompose (fromCanonical ξ η hξ ≫ fromCanonical η ξ hη) = ξ.postcompose (𝟙 N)
    rw [postcompose_comp, fromCanonical_reads, fromCanonical_reads, postcompose_id]

theorem canonicalComparison_hom_reads (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit) :
    η.postcompose (canonicalComparison η ξ hη hξ).hom = ξ :=
  fromCanonical_reads η ξ hη

theorem canonicalComparison_hom_unique (hη : η.IsCanonicalPullbackUnit) (hξ : ξ.IsCanonicalPullbackUnit)
    (f : M ⟶ N) (read : η.postcompose f = ξ) :
    f = (canonicalComparison η ξ hη hξ).hom :=
  (hη N).1 (read.trans (canonicalComparison_hom_reads η ξ hη hξ).symm)

#print axioms canonicalComparison
#print axioms canonicalComparison_hom_reads
#print axioms canonicalComparison_hom_unique
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
