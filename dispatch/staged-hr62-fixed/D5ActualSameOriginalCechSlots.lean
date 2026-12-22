import D5ActualSameOriginalAffineEndBaseLinearFace
import D5ActualCechEndSectionFaces

/-! Comparison of the genuine End slots on an actual ordered
cover. One equality of inverse intersections and the two original
affine tensor units determine every comparison. Both sets of
face maps are the already-defined restrictions of the actual T. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}

structure NativeActualSameOriginalCechComparison
    (W : Fin m → X.Opens) (L : Fin m → Y.Opens)
    (η₁ : NativeActualRelativeSectionUnit g U V₁) (η₂ : NativeActualRelativeSectionUnit g U V₂) where
  same : ∀ s, g ⁻¹ᵁ (nativeAtlasFiniteIntersection W s) = nativeAtlasFiniteIntersection L s
  first : ∀ s : Finset (Fin m), s.Nonempty → η₁.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s)
  second : ∀ s : Finset (Fin m), s.Nonempty → η₂.IsActualAffineBaseChange (nativeAtlasFiniteIntersection W s)

namespace NativeActualSameOriginalCechComparison
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
variable (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
variable (a : B →+* chartRing (⊤ : Y.Opens))

def slotLinear (s : Finset (Fin m)) (hs : s.Nonempty) :
    letI : Module B (NativeActualCechEndSlot L V₁ s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₁
    letI : Module B (NativeActualCechEndSlot L V₂ s) :=
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₂
    NativeActualCechEndSlot L V₁ s ≃ₗ[B] NativeActualCechEndSlot L V₂ s :=
  actualSameOriginalAffineEndBaseLinearOnOpen a (nativeAtlasFiniteIntersection W s)
    η₁ η₂ (C.first s hs) (C.second s hs) (C.same s)

theorem slotLinear_face (P : NativeActualCechLocalizedFaces L V₁)
    (Q : NativeActualCechLocalizedFaces L V₂)
    {s t : Finset (Fin m)} (hs : s.Nonempty) (ht : t.Nonempty) (h : s ⊆ t)
    (f : NativeActualCechEndSlot L V₁ s) :
    letI : ∀ v, Module B (NativeActualCechEndSlot L V₁ v) := fun v =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) V₁
    letI : ∀ v, Module B (NativeActualCechEndSlot L V₂ v) := fun v =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L v) V₂
    (Q.nonemptyRestrictions a).restrict hs h (C.slotLinear a s hs f) =
      C.slotLinear a t ht ((P.nonemptyRestrictions a).restrict hs h f) := by
  change (Q.face hs h).map (C.slotLinear a s hs f) =
    C.slotLinear a t ht ((P.face hs h).map f)
  exact actualSameOriginalAffineEndBaseLinearOnOpen_face a η₁ η₂
    (nativeAtlasFiniteIntersection_subset W h) (C.first s hs) (C.second s hs)
    (C.first t ht) (C.second t ht) (C.same s) (C.same t) (nativeAtlasFiniteIntersection_subset L h)
    (P.denominators hs h) (Q.denominators hs h) (Q.ringLoc hs h) (Q.modLoc hs h) (P.face hs h) (Q.face hs h) f

#print axioms slotLinear
#print axioms slotLinear_face
end NativeActualSameOriginalCechComparison
end HigherReconstruction.D5ActualAffine
end
