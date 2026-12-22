import D5ActualSameOriginalCechGlobalHZero
import D5ActualSameOriginalAffineEndRingOnOpen
import D5ActualGlobalEndAlgebraScalar

/-! The actual H⁰ comparison is a ring equivalence in the original
orientation. Multiplication is detected on the real singleton
slots by their faithful augmentation and fixed affine conjugation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u v

private def sameOriginalRingHom_of_faithful_reads {A C : Type u} [Ring A] [Ring C]
    {I : Type v} {E : I → Type u} [∀ s, Ring (E s)]
    (pA : ∀ s, A →+* E s) (pC : ∀ s, C →+* E s)
    (sep : ∀ x y : C, (∀ s, pC s x = pC s y) → x = y) (f : A → C)
    (reads : ∀ s x, pC s (f x) = pA s x) : A →+* C where
  toFun := f
  map_zero' := sep _ _ (fun s => (reads s 0).trans ((pA s).map_zero.trans (pC s).map_zero.symm))
  map_one' := sep _ _ (fun s => (reads s 1).trans ((pA s).map_one.trans (pC s).map_one.symm))
  map_add' x y := sep _ _ (fun s => (reads s (x+y)).trans (((pA s).map_add x y).trans
    ((congrArg₂ (· + ·) (reads s x).symm (reads s y).symm).trans ((pC s).map_add (f x) (f y)).symm)))
  map_mul' x y := sep _ _ (fun s => (reads s (x*y)).trans (((pA s).map_mul x y).trans
    ((congrArg₂ (· * ·) (reads s x).symm (reads s y).symm).trans ((pC s).map_mul (f x) (f y)).symm)))

namespace NativeActualSameOriginalCechComparison
variable {X Y : Scheme.{u}} {g : Y ⟶ X} {U : X.Modules} {V₁ V₂ : Y.Modules}
variable {B : Type u} [CommRing B] {m : ℕ} {W : Fin m → X.Opens} {L : Fin m → Y.Opens}
variable {η₁ : NativeActualRelativeSectionUnit g U V₁} {η₂ : NativeActualRelativeSectionUnit g U V₂}
variable (C : NativeActualSameOriginalCechComparison W L η₁ η₂)
variable (a : B →+* chartRing (⊤ : Y.Opens))
variable (P : NativeActualCechLocalizedFaces L V₁) (Q : NativeActualCechLocalizedFaces L V₂)
variable (cover : (⨆ j, L j) = ⊤)
variable (overlap₂ : ∀ s t : Intersection m 0,
  NativeOriginalAtlasOverlapData V₂ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))

def slotRing (s : Finset (Fin m)) (hs : s.Nonempty) :
    NativeActualCechEndSlot L V₁ s ≃+* NativeActualCechEndSlot L V₂ s :=
  actualSameOriginalAffineEndRingEquivOnOpen (nativeAtlasFiniteIntersection W s)
    η₁ η₂ (C.first s hs) (C.second s hs) (C.same s)

theorem slotRing_linearReads (s : Finset (Fin m)) (hs : s.Nonempty) (f : NativeActualCechEndSlot L V₁ s) :
    C.slotLinear a s hs f = C.slotRing s hs f :=
  actualSameOriginalAffineEndBaseLinearOnOpen_ringReads _ _ _ _ _ _ _ _

private def globalEnd_evalRing (V : Y.Modules) (s : Intersection m 0) :
    End V →+* NativeActualCechEndSlot L V s.val := by
  let I := nativeActualCechZeroOpen L s
  letI : Algebra B (End V) := nativeActualGlobalEndBaseAlgebra a V
  letI : Algebra B (NativeActualEndOnOpen V I) := nativeActualEndOnOpenBaseAlgebra a I V
  exact (nativeActualGlobalEnd_evalAlg a I V).toRingHom

def globalEndRingHom : End V₁ →+* End V₂ := by
  let pC (s : Intersection m 0) := globalEnd_evalRing (L:=L) a V₂ s
  let pA (s : Intersection m 0) :=
    (C.slotRing s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))).toRingHom.comp
      (globalEnd_evalRing (L:=L) a V₁ s)
  exact sameOriginalRingHom_of_faithful_reads pA pC
    (fun x y h => Q.originalEntry_injective a cover overlap₂ (funext fun s => h s))
    (C.globalEnd a P Q cover overlap₂) (fun s f =>
      (C.globalEnd_reads_actualZeroSlot a P Q cover overlap₂ f s).trans
        (C.slotRing_linearReads a s.val _ _))

def globalEndRingEquiv
    (overlap₁ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t)) :
    End V₁ ≃+* End V₂ :=
  RingEquiv.ofBijective (C.globalEndRingHom a P Q cover overlap₂)
    (C.globalEnd_bijective a P Q cover overlap₂ overlap₁)

theorem globalEndRingEquiv_reads
    (overlap₁ : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData V₁ (nativeActualCechZeroOpen L s) (nativeActualCechZeroOpen L t))
    (f : End V₁) (s : Intersection m 0) :
    evalLinear (nativeActualCechZeroOpen L s) V₂ (C.globalEndRingEquiv a P Q cover overlap₂ overlap₁ f) =
      C.slotRing s.val (Finset.card_pos.mp (s.property.symm ▸ Nat.succ_pos 0))
        (evalLinear (nativeActualCechZeroOpen L s) V₁ f) :=
  (C.globalEnd_reads_actualZeroSlot a P Q cover overlap₂ f s).trans (C.slotRing_linearReads a s.val _ _)

#print axioms slotRing_linearReads
#print axioms globalEndRingHom
#print axioms globalEndRingEquiv
#print axioms globalEndRingEquiv_reads
end NativeActualSameOriginalCechComparison
end HigherReconstruction.D5ActualAffine
end
