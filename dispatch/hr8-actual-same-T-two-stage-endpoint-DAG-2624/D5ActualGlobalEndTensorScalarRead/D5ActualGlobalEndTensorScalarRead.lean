import D5ActualCechSameCoverMarkedGlobal

/-! Package the actual global endomorphism comparison together
with its genuine global-structure scalar readback. If two named
scalar homomorphisms are equal, transport the comparison and
its readback together; never choose a second End isomorphism. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]

structure NativeActualGlobalEndTensorScalarRead (g : Y ⟶ X) (T : X.Modules) (T' : Y.Modules)
    (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens)) where
  ringIso :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    letI : Algebra A (End T') := nativeActualGlobalEndBaseAlgebra aY T'
    (A ⊗[B] End T) ≃ₐ[A] End T'
  reads :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra aX T
    ∀ r : chartRing (⊤ : X.Opens),
      ringIso ((1 : A) ⊗ₜ[B] nativeActualGlobalEnd_scalar T r) =
        nativeActualGlobalEnd_scalar T' (g.appTop.hom r)

namespace NativeActualGlobalEndTensorScalarRead
variable {m : ℕ} {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX bX : B →+* chartRing (⊤ : X.Opens)} {aY bY : A →+* chartRing (⊤ : Y.Opens)}
variable {C : NativeActualCechPullbackData g U T T' aX aY} {P : NativeActualCechLocalizedFaces U T}

def ofCechHZero (H : NativeActualGlobalHZeroWithRead C P)
    (Q : NativeActualCechLocalizedFaces (nativeActualInverseAtlas g U) T')
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0, NativeOriginalAtlasOverlapData T'
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) s)
      (nativeActualCechZeroOpen (nativeActualInverseAtlas g U) t)) :
    NativeActualGlobalEndTensorScalarRead g T T' aX aY :=
  ⟨H.ringIso, H.ringIso_reads_global_structure_scalar Q cover overlap⟩

def congrScalars
    (D : NativeActualGlobalEndTensorScalarRead g T T' aX aY)
    (sameX : aX = bX) (sameY : aY = bY) :
    NativeActualGlobalEndTensorScalarRead g T T' bX bY := by
  subst bX
  subst bY
  exact D

#print axioms ofCechHZero
#print axioms congrScalars
end NativeActualGlobalEndTensorScalarRead
end HigherReconstruction.D5ActualAffine
end
