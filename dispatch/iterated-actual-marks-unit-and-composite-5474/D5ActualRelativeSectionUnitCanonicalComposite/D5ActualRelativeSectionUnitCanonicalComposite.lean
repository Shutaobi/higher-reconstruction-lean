import D5ActualRelativeSectionUnitIteratedDirectImage
import D5ActualRelativeSectionUnitUniversal

/-! Canonical pullback units compose on literal successive scheme
morphisms. This is the genuine composition of their ordinary
universal properties, not an inference from only the finite cover. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y Z : Scheme.{u}} {g : Y ⟶ X} {h : Z ⟶ Y}
variable {U : X.Modules} {V : Y.Modules} {W : Z.Modules}

theorem alongComposite_isCanonicalPullbackUnit
    (η : NativeActualRelativeSectionUnit g U V)
    (θ : NativeActualRelativeSectionUnit h V W)
    (hη : η.IsCanonicalPullbackUnit) (hθ : θ.IsCanonicalPullbackUnit) :
    (η.alongComposite θ).IsCanonicalPullbackUnit := by
  intro P
  let i : NativeActualRelativeSectionUnit (h ≫ g) U P ≃
      NativeActualRelativeSectionUnit g U (nativeActualModuleDirectImage h P) :=
    throughDirectImage
  let j : NativeActualRelativeSectionUnit h V P ≃ (V ⟶ nativeActualModuleDirectImage h P) :=
    actualDirectImageHomEquiv
  have b : Function.Bijective (fun f : W ⟶ P => η.postcompose (j (θ.postcompose f))) :=
    (hη _).comp (j.bijective.comp (hθ P))
  have read (f : W ⟶ P) :
      i ((η.alongComposite θ).postcompose f) = η.postcompose (j (θ.postcompose f)) :=
    throughDirectImage_composite_postcompose η θ f
  constructor
  · intro f e same
    apply b.1
    exact (read f).symm.trans ((congrArg i same).trans (read e))
  · intro ξ
    obtain ⟨f, hf⟩ := b.2 (i ξ)
    exact ⟨f, i.injective ((read f).trans hf)⟩

theorem transport_isCanonicalPullbackUnit
    {g₁ g₂ : Y ⟶ X} (e : g₁ = g₂) (η : NativeActualRelativeSectionUnit g₁ U V)
    (hη : η.IsCanonicalPullbackUnit) :
    ((e ▸ η) : NativeActualRelativeSectionUnit g₂ U V).IsCanonicalPullbackUnit := by
  cases e
  exact hη

#print axioms alongComposite_isCanonicalPullbackUnit
#print axioms transport_isCanonicalPullbackUnit
end HigherReconstruction.D5ActualAffine.NativeActualRelativeSectionUnit
end
