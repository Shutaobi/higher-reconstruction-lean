import D5ActualCechTwoStageMarkedRead
import D5ActualGlobalMarkedCornerScalarProduct
import D5ActualContractionGammaNaturality

/-! The comparison of two genuine base changes sends the original global
Γ(O) scalar in the marked corner to the scalar in the pulled-back corner.
All maps in the concluding contraction-target form are the actual maps
of the same original morphism and its specified completion. -/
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

theorem completedRingIso_reads_scalarCorner
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (j'' : nativeStructureModule Z ⟶ T'') (p'' : T'' ⟶ nativeStructureModule Z)
    (e₀ : End T) (e₀'' : End T'') (mark : p ≫ j = e₀) (mark'' : p'' ≫ j'' = e₀'')
    (r : chartRing (⊤ : X.Opens))
    (readScalar :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
        nativeActualGlobalEnd_scalarRingHom T'' ((k ≫ g).appTop.hom r))
    (readMark :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] e₀) = e₀'') :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] actualMarkedGlobalCornerLift j p
      (nativeActualGlobalEnd_scalar (nativeStructureModule X) r)) =
      actualMarkedGlobalCornerLift j'' p''
        (nativeActualGlobalEnd_scalar (nativeStructureModule Z) ((k ≫ g).appTop.hom r)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra D (End T'') := nativeActualGlobalEndBaseAlgebra aZ T''
  rw [actualMarkedGlobalCornerLift_scalar_eq j p e₀ mark,
    actualMarkedGlobalCornerLift_scalar_eq j'' p'' e₀'' mark'']
  have ht (f h : End T) : ((1 : D) ⊗ₜ[B] (f * h)) = ((1 : D) ⊗ₜ[B] f) * ((1 : D) ⊗ₜ[B] h) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [ht, map_mul, readScalar, readMark]

theorem completedRingIso_reads_contractionMarkedCorner
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    {R S : CommRingCat.{u}} (π : X ⟶ Spec R) (π'' : Z ⟶ Spec S)
    (a : R ⟶ S) (square : (k ≫ g) ≫ π = π'' ≫ Spec.map a)
    (unit : IsIso π.c) (unit'' : IsIso π''.c)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X)
    (j'' : nativeStructureModule Z ⟶ T'') (p'' : T'' ⟶ nativeStructureModule Z)
    (split : j ≫ p = 𝟙 (nativeStructureModule X)) (split'' : j'' ≫ p'' = 𝟙 (nativeStructureModule Z))
    (e₀ : End T) (e₀'' : End T'') (mark : p ≫ j = e₀) (mark'' : p'' ≫ j'' = e₀'')
    (r : R)
    (readScalar :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      let b := nativeActualContractionGammaRingEquiv π unit r
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T b) =
        nativeActualGlobalEnd_scalarRingHom T'' ((k ≫ g).appTop.hom b))
    (readMark :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] e₀) = e₀'') :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B]
      (nativeActualContractionMarkedGammaCorner π unit j p split e₀ mark r).val) =
      (nativeActualContractionMarkedGammaCorner π'' unit'' j'' p'' split'' e₀'' mark'' (a.hom r)).val := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  let b := nativeActualContractionGammaRingEquiv π unit r
  change H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] actualMarkedGlobalCornerLift j p
    (nativeActualGlobalEnd_scalar (nativeStructureModule X) b)) =
    actualMarkedGlobalCornerLift j'' p'' (nativeActualGlobalEnd_scalar (nativeStructureModule Z)
      (nativeActualContractionGammaRingEquiv π'' unit'' (a.hom r)))
  rw [completedRingIso_reads_scalarCorner H₁ H₂ j p j'' p'' e₀ e₀'' mark mark'' b readScalar readMark,
    nativeActualContractionGammaRingEquiv_natural π π'' (k ≫ g) a square unit unit'' r]

#print axioms completedRingIso_reads_scalarCorner
#print axioms completedRingIso_reads_contractionMarkedCorner
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
