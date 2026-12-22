import D5ActualSameOriginalCechSlots
import D5ActualCechSignedTraceComparison

/-! The two genuine End complexes of the same originally chosen U
compare in *all* ordered degrees with the original alternating signs.
No target identification is used as an input to a differential. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
variable (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
variable (a : B →+* chartRing (⊤ : Y.Opens))

def degreeLinear (n : ℕ) :
    letI : ∀ s, Module B (NativeActualCechEndSlot L V₁ s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₁
    letI : ∀ s, Module B (NativeActualCechEndSlot L V₂ s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₂
    Slots (NativeActualCechEndSlot L V₁) n ≃ₗ[B] Slots (NativeActualCechEndSlot L V₂) n := by
  letI : ∀ s, Module B (NativeActualCechEndSlot L V₁ s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₁
  letI : ∀ s, Module B (NativeActualCechEndSlot L V₂ s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₂
  exact actualTraceDiagramDegreeEquiv (C.slotLinear a) n

theorem degreeLinear_signed_commute
    (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
    (n : ℕ) (x : Slots (NativeActualCechEndSlot L V₁) n) :
    Q.signedEndDelta a n (C.degreeLinear a n x) =
      C.degreeLinear a (n+1) (P.signedEndDelta a n x) := by
  letI : ∀ s, Module B (NativeActualCechEndSlot L V₁ s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₁
  letI : ∀ s, Module B (NativeActualCechEndSlot L V₂ s) := fun s =>
    nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection L s) V₂
  exact actualTraceDiagramDegreeEquiv_delta (P.nonemptyRestrictions a) (Q.nonemptyRestrictions a)
    (C.slotLinear a) (fun hs ht h f => C.slotLinear_face a P Q hs ht h f) n x

#print axioms degreeLinear
#print axioms degreeLinear_signed_commute
end HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
end
