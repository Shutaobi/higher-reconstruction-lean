import D5ActualCechEndSectionFaces
import D5ActualChartOuterBaseEndPullback
import D5ActualPullbackSectionsNaturalTwo
import D5ActualEndOpenEqualityTransport

/-! The named affine data for the actual inverse ordered atlas, on
the same T and its specified pullback T'. No comparison is required
on empty faces or on every open of X. The natural unit really is
one morphism of the actual section presheaves. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct
universe u
variable {X Y : Scheme.{u}} {B A : Type u} [CommRing B] [CommRing A] [Algebra B A]
variable {m : ℕ}

abbrev nativeActualInverseAtlas (g : Y ⟶ X) (U : Fin m → X.Opens) : Fin m → Y.Opens :=
  fun i => g ⁻¹ᵁ U i

structure NativeActualCechPullbackData (g : Y ⟶ X) (U : Fin m → X.Opens) (T : X.Modules) (T' : Y.Modules)
    (aX : B →+* chartRing (⊤ : X.Opens)) (aY : A →+* chartRing (⊤ : Y.Opens)) where
  pullSection : ∀ s : Finset (Fin m), s.Nonempty →
    NativeActualChartModulePullback g (nativeAtlasFiniteIntersection U s) T T'
  pullRing : ∀ s : Finset (Fin m), s.Nonempty →
    NativeActualOuterRingSquare g (nativeAtlasFiniteIntersection U s) aX aY
  unitNat : T.val.presheaf ⟶ nativeActualSectionsOnPreimages g T'
  reads : ∀ (s : Finset (Fin m)) (hs : s.Nonempty) (x : chartSections (nativeAtlasFiniteIntersection U s) T),
    unitNat.app (op (nativeAtlasFiniteIntersection U s)) x = (pullSection s hs).sections x

namespace NativeActualCechPullbackData
variable {g : Y ⟶ X} {U : Fin m → X.Opens} {T : X.Modules} {T' : Y.Modules}
variable {aX : B →+* chartRing (⊤ : X.Opens)} {aY : A →+* chartRing (⊤ : Y.Opens)}

def betaAlg (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T) (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Algebra B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : Algebra A (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s) :=
      nativeActualEndOnOpenBaseAlgebra aY (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    (A ⊗[B] NativeActualCechEndSlot U T s) ≃ₐ[A] NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s := by
  let W := nativeAtlasFiniteIntersection U s
  let W' := nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  letI : Algebra A (NativeActualEndOnOpen T' W') := nativeActualEndOnOpenBaseAlgebra aY W' T'
  letI : Algebra A (NativeActualEndOnOpen T' (g ⁻¹ᵁ W)) := nativeActualEndOnOpenBaseAlgebra aY (g ⁻¹ᵁ W) T'
  exact ((C.pullSection s hs).actualOuterEndPullbackAlg (C.pullRing s hs) (P.fin s hs) (P.proj s hs)).trans
    (nativeActualEndOpenAlgebraCongr aY T' (nativeAtlasFiniteIntersection_preimage g U s))

def betaBaseLinear (C : NativeActualCechPullbackData g U T T' aX aY)
    (P : NativeActualCechLocalizedFaces U T) (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Algebra B (NativeActualCechEndSlot U T s) :=
      nativeActualEndOnOpenBaseAlgebra aX (nativeAtlasFiniteIntersection U s) T
    letI : Module B (NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s) :=
      nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A))
        (nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s) T'
    (A ⊗[B] NativeActualCechEndSlot U T s) ≃ₗ[B] NativeActualCechEndSlot (nativeActualInverseAtlas g U) T' s := by
  let W := nativeAtlasFiniteIntersection U s
  let W' := nativeAtlasFiniteIntersection (nativeActualInverseAtlas g U) s
  letI : Algebra B (NativeActualEndOnOpen T W) := nativeActualEndOnOpenBaseAlgebra aX W T
  letI : Algebra A (NativeActualEndOnOpen T' W') := nativeActualEndOnOpenBaseAlgebra aY W' T'
  letI : Module B (NativeActualEndOnOpen T' W') :=
    nativeActualEndOnOpenBaseModule (aY.comp (algebraMap B A)) W' T'
  letI : IsScalarTower B A (NativeActualEndOnOpen T' W') := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  exact (C.betaAlg P s hs).toLinearEquiv.restrictScalars B

#print axioms betaAlg
#print axioms betaBaseLinear
end NativeActualCechPullbackData
end HigherReconstruction.D5ActualAffine
end
