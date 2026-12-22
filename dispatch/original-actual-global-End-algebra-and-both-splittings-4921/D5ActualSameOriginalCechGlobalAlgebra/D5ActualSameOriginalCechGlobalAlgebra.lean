import D5ActualSameOriginalCechGlobalEndRing

/-! Carry the same actual target scalar on the global End equivalence.
The check is made in the real zero slots, on the same affine linear
equivalences used for the signed Čech proof. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
universe u
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
variable (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
variable (a : B →+* chartRing (⊤ : Y.Opens))

theorem slotRing_originalScalar (s : Finset (Fin m)) (hs : s.Nonempty) (b : B) :
    letI : Algebra B (NativeActualCechEndSlot L V₁ s) :=
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₁
    letI : Algebra B (NativeActualCechEndSlot L V₂ s) :=
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₂
    C.slotRing s hs (algebraMap B (NativeActualCechEndSlot L V₁ s) b) =
      algebraMap B (NativeActualCechEndSlot L V₂ s) b := by
  let R₁ := NativeActualCechEndSlot L V₁ s
  let R₂ := NativeActualCechEndSlot L V₂ s
  letI : Algebra B R₁ := nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₁
  letI : Algebra B R₂ := nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection L s) V₂
  let e : R₁ ≃ₗ[B] R₂ := C.slotLinear a s hs
  have h₁ : b • (1 : R₁) = algebraMap B R₁ b := by rw [Algebra.smul_def, mul_one]
  have h₂ : b • (1 : R₂) = algebraMap B R₂ b := by rw [Algebra.smul_def, mul_one]
  have u : e 1 = 1 := (C.slotRing_linearReads a s hs 1).trans (C.slotRing s hs).map_one
  calc
    _ = e (algebraMap B R₁ b) := (C.slotRing_linearReads a s hs _).symm
    _ = e (b • (1 : R₁)) := congrArg e h₁.symm
    _ = b • e (1 : R₁) := e.map_smul b 1
    _ = b • (1 : R₂) := congrArg (fun z : R₂ => b • z) u
    _ = _ := h₂

variable (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
variable (cover : (⨆ j, L j) = ⊤)
variable (overlap₁ : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
variable (overlap₂ : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData V₂ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

theorem globalEndRingEquiv_originalScalar (b : B) :
    letI : Algebra B (End V₁) := nativeActualGlobalEndBaseAlgebra a V₁
    letI : Algebra B (End V₂) := nativeActualGlobalEndBaseAlgebra a V₂
    C.globalEndRingEquiv a P Q cover overlap₂ overlap₁ (algebraMap B (End V₁) b) = algebraMap B (End V₂) b := by
  letI : Algebra B (End V₁) := nativeActualGlobalEndBaseAlgebra a V₁
  letI : Algebra B (End V₂) := nativeActualGlobalEndBaseAlgebra a V₂
  apply Q.originalEntry_injective a cover overlap₂
  funext s
  let I := nativeActualCechZeroOpen L s
  let hs : s.val.Nonempty := Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0)
  letI : Algebra B (NativeActualEndOnOpen V₁ I) := nativeActualEndOnOpenBaseAlgebra a I V₁
  letI : Algebra B (NativeActualEndOnOpen V₂ I) := nativeActualEndOnOpenBaseAlgebra a I V₂
  let r₁ := nativeActualGlobalEnd_evalAlg a I V₁
  let r₂ := nativeActualGlobalEnd_evalAlg a I V₂
  change r₂ (C.globalEndRingEquiv a P Q cover overlap₂ overlap₁ (algebraMap B (End V₁) b)) =
    r₂ (algebraMap B (End V₂) b)
  exact (C.globalEndRingEquiv_reads a P Q cover overlap₂ overlap₁ _ s).trans
    ((congrArg (C.slotRing s.val hs) (r₁.commutes b)).trans
      ((C.slotRing_originalScalar a s.val hs b).trans (r₂.commutes b).symm))

def globalEndAlgEquiv :
    letI : Algebra B (End V₁) := nativeActualGlobalEndBaseAlgebra a V₁
    letI : Algebra B (End V₂) := nativeActualGlobalEndBaseAlgebra a V₂
    End V₁ ≃ₐ[B] End V₂ := by
  letI : Algebra B (End V₁) := nativeActualGlobalEndBaseAlgebra a V₁
  letI : Algebra B (End V₂) := nativeActualGlobalEndBaseAlgebra a V₂
  exact AlgEquiv.ofRingEquiv (f := C.globalEndRingEquiv a P Q cover overlap₂ overlap₁)
    (C.globalEndRingEquiv_originalScalar a P Q cover overlap₁ overlap₂)

#print axioms slotRing_originalScalar
#print axioms globalEndRingEquiv_originalScalar
#print axioms globalEndAlgEquiv
end HigherReconstruction.D5ActualAffine.NativeActualSameOriginalCechComparison
end
