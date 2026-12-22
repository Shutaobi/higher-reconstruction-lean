import D5ActualCechTwoStageGlobalCompose
import D5ActualCechSameCoverMarkedGlobal

/-! Keep the two original global reads when composing the actual comparison
through the same intermediate scheme and the same pulled-back marked T'.
The two inputs below are precisely the conclusions of the single-stage
actual marked read, proven on that stage's genuine inverse cover. -/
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

theorem completedRingIso_reads_scalar
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    (r : chartRing (⊤ : X.Opens))
    (read₁ :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.ringIso ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
        nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r))
    (read₂ :
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      H₂.ringIso ((1 : D) ⊗ₜ[A] nativeActualGlobalEnd_scalarRingHom T' (g.appTop.hom r)) =
        nativeActualGlobalEnd_scalarRingHom T'' (k.appTop.hom (g.appTop.hom r))) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] nativeActualGlobalEnd_scalarRingHom T r) =
      nativeActualGlobalEnd_scalarRingHom T'' ((k ≫ g).appTop.hom r) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  rw [completedRingIso_tmul, read₁, read₂, Scheme.comp_appTop] <;> rfl

theorem completedRingIso_reads_projector
    (H₁ : NativeActualGlobalHZeroWithRead C₁ P) (H₂ : NativeActualGlobalHZeroWithRead C₂ Q)
    (e₀ : End T) (e₀' : End T') (e₀'' : End T'')
    (read₁ :
      letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
      H₁.ringIso ((1 : A) ⊗ₜ[B] e₀) = e₀')
    (read₂ :
      letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
      H₂.ringIso ((1 : D) ⊗ₜ[A] e₀') = e₀'') :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    H₁.completedRingIso H₂ ((1 : D) ⊗ₜ[B] e₀) = e₀'' := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
  letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
  rw [completedRingIso_tmul, read₁, read₂]

#print axioms completedRingIso_reads_scalar
#print axioms completedRingIso_reads_projector
end HigherReconstruction.D5ActualAffine.NativeActualGlobalHZeroWithRead
end
