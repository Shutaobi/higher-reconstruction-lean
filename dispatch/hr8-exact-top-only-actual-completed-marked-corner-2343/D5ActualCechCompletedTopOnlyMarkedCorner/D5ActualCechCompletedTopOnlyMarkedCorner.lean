import D5ActualCechCompletedMarkedCorner
import D5ActualContractionTopOnlyMarkedCorner

/-! The actual completed comparison sends the true contraction corner
with its original mark to the true completed contraction corner. The
only affine target comparison assumed is each actual appTop; the new
one comes from the Γ tensor calculation, not a new Stein factor. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u
variable {X Y Z : Scheme.{u}} {B A D : Type u}
variable [CommRing B] [CommRing A] [CommRing D]
variable [Algebra B A] [Algebra A D] [Algebra B D] [IsScalarTower B A D]
variable {m : ℕ} {g : Y ⟶ X} {k : Z ⟶ Y} {U : Fin m → X.Opens}
variable {T : X.Modules} {T' : Y.Modules} {T'' : Z.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)}
variable {aY : A →+* chartRing (⊤ : Y.Opens)}
variable {aZ : D →+* chartRing (⊤ : Z.Opens)}
variable {C₁ : NativeActualCechPullbackData g U T T' aX aY}
variable {C₂ : NativeActualCechPullbackData k (nativeActualInverseAtlas g U) T' T'' aY aZ}
variable {P : NativeActualCechLocalizedFaces U T}
variable {Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T'}

theorem completedRingIso_reads_contractionTopOnlyMarkedCorner
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    {R S : CommRingCat.{u}} (π : X ⟶ Spec R) (π'' : Z ⟶ Spec S)
    (a : R ⟶ S) (square : (k ≫ g) ≫ π = π'' ≫ Spec.map a)
    (top₀ : IsIso π.appTop) (top₂ : IsIso π''.appTop)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (j'' : nativeStructureModule Z ⟶ T'') (p'' : T'' ⟶ nativeStructureModule Z)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (split'' : j'' ≫ p'' = 𝟙 (nativeStructureModule Z))
    (e₀ : End T) (e₀'' : End T'') (mark : p ≫ j = e₀) (mark'' : p'' ≫ j'' = e₀'')
    (r : R)
    (readScalar :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      let b := nativeActualContractionGammaHom π r
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T b) =
        nativeActualGlobalEnd_scalarRingHom T'' ((k ≫ g).appTop.hom b))
    (readMark :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] e₀) = e₀'') :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B]
      (nativeActualContractionTopOnlyMarkedCorner π top₀ j p split e₀ mark r).val) =
      (nativeActualContractionTopOnlyMarkedCorner π'' top₂ j'' p'' split'' e₀'' mark'' (a.hom r)).val := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  let b := nativeActualContractionGammaHom π r
  change H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] actualMarkedGlobalCornerLift j p
    (nativeActualGlobalEnd_scalar (nativeStructureModule X) b)) =
    actualMarkedGlobalCornerLift j'' p'' (nativeActualGlobalEnd_scalar (nativeStructureModule Z)
      (nativeActualContractionGammaHom π'' (a.hom r)))
  rw [completedRingIso_reads_scalarCorner H₁ H₂ j p j'' p'' e₀ e₀'' mark mark'' b readScalar readMark,
    nativeActualContractionGammaHom_natural π π'' (k ≫ g) a square r]

#print axioms completedRingIso_reads_contractionTopOnlyMarkedCorner
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
