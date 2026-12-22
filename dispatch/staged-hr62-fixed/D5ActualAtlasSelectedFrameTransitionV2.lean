import D5ActualAtlasSelectedFrameMark
import D5ActualAtlasSelectedFrameLocality

/-! The two chosen local frames may use different coordinates on an
actual overlap.  Check the genuine invertible transition on each
original basis vector; no compatibility of independently chosen
target trivializations or replacement of the marked O is assumed. -/
noncomputable section

namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u v
variable {X : Scheme.{u}} {I : Type v} [DecidableEq I]
variable {T : X.Modules} {U W : X.Opens}

abbrev NativeActualFrameTransition (I : Type v) (W : X.Opens) :=
  (I → chartRing W) ≃ₗ[chartRing W] (I → chartRing W)

def NativeActualFreeFrameMatrixReads (h : W ≤ U) (F : NativeActualFreeFrame I T U)
    (G : NativeActualFreeFrame I T W) (C : NativeActualFrameTransition I W) : Prop :=
  ∀ i : I, G (nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i)) =
    C (Pi.single i (1 : chartRing W))

theorem nativeActualFreeFrameMatrixReads_aligned
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W)
    (C : NativeActualFrameTransition I W) (reads : NativeActualFreeFrameMatrixReads h F G C) :
    NativeActualFreeFrameFaceReads h F (G.trans C.symm) := by
  intro i
  apply (G.trans C.symm).injective
  change C.symm (G (nativeActualSectionsRestriction U W h T (nativeActualFreeFrameVector F i))) =
    (G.trans C.symm) ((G.trans C.symm).symm (Pi.single i (1 : chartRing W)))
  rw [(G.trans C.symm).apply_symm_apply, reads i, C.symm_apply_apply]

theorem nativeActualFreeFrameMatrixReads_localizes [Fintype I]
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W)
    (C : NativeActualFrameTransition I W) (reads : NativeActualFreeFrameMatrixReads h F G C)
    (S : Submonoid (chartRing U))
    (ringLoc :
      letI : Algebra (chartRing U) (chartRing W) := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
      IsLocalization S (chartRing W)) :
    letI : Module (chartRing U) (chartSections W T) := nativeActualSectionModule U W h T
    IsLocalizedModule S
      (show chartSections U T →ₗ[chartRing U] chartSections W T from
        nativeActualSectionsRestriction U W h T) :=
  nativeActualFreeFrameFaceReads_localizes h F (G.trans C.symm)
    (nativeActualFreeFrameMatrixReads_aligned h F G C reads) S ringLoc

theorem nativeActualFreeFrameMatrixReads_marked [Fintype I]
    (h : W ≤ U) (F : NativeActualFreeFrame I T U) (G : NativeActualFreeFrame I T W)
    (C : NativeActualFrameTransition I W) (reads : NativeActualFreeFrameMatrixReads h F G C)
    (j : nativeStructureModule X ⟶ T) (p : T ⟶ nativeStructureModule X) (e₀ : T ⟶ T)
    (eMark : p ≫ j = e₀) (i₀ : I)
    (source : NativeActualFreeFrameMarked U F j p i₀) :
    G (j.val.app (op W) (1 : chartRing W)) = C (Pi.single i₀ (1 : chartRing W)) ∧
    (∀ x : chartSections W T, p.val.app (op W) x = (C.symm (G x)) i₀) ∧
    (∀ x : chartSections W T,
      G (evalLinear W T e₀ x) = C (Pi.single i₀ ((C.symm (G x)) i₀))) := by
  let H := G.trans C.symm
  have carried : NativeActualFreeFrameMarked W H j p i₀ :=
    nativeActualFreeFrameMarked_restrict h F H j p i₀ source
      (nativeActualFreeFrameMatrixReads_aligned h F G C reads)
  constructor
  · apply C.symm.injective
    rw [C.symm_apply_apply]
    change H (j.val.app (op W) (1 : chartRing W)) = Pi.single i₀ (1 : chartRing W)
    rw [carried.unit, nativeActualFreeFrameVector, H.apply_symm_apply]
  · refine ⟨carried.projection, ?_⟩
    intro x
    apply C.symm.injective
    rw [C.symm_apply_apply]
    exact nativeActualFreeFrameMarked_projector_read H j p e₀ eMark i₀ carried x

#print axioms nativeActualFreeFrameMatrixReads_aligned
#print axioms nativeActualFreeFrameMatrixReads_localizes
#print axioms nativeActualFreeFrameMatrixReads_marked
end HigherReconstruction.D5ActualAffine
end
