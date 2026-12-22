import D5ActualContractionGammaHomNaturality

/-! The marked corner of a contraction only needs its actual affine
target's top-section comparison, not the stronger sheaf-wide isomorphism.
This is the correct form after an exact Γ(O) base-change calculation. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
universe u
variable {X : Scheme.{u}} {R : CommRingCat.{u}}

def nativeActualContractionTopOnlyMarkedCorner
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) :
    R ≃ {f : End T // e₀ ≫ f ≫ e₀ = f} :=
  (nativeActualContractionGammaEquivOfTop π topIso).toEquiv.trans
    ((nativeActualGlobalStructureEndRingEquiv X).toEquiv.trans (actualMarkedGlobalCornerEquiv j p split e₀ mark))

theorem nativeActualContractionTopOnlyMarkedCorner_reads
    (π : X ⟶ Spec R) (topIso : IsIso π.appTop)
    {T : X.Modules} (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (e₀ : End T) (mark : p ≫ j = e₀) (r : R) :
    (nativeActualContractionTopOnlyMarkedCorner π topIso j p split e₀ mark r).val =
      actualMarkedGlobalCornerLift j p
        (nativeActualGlobalEnd_scalar (nativeStructureModule X) (nativeActualContractionGammaHom π r)) := rfl

#print axioms nativeActualContractionTopOnlyMarkedCorner
#print axioms nativeActualContractionTopOnlyMarkedCorner_reads
end HigherReconstruction.D5ActualAffine
end
