import D5GeoKMAffineGraphClosureUniversal
import D5GeoKMUniversalOriginalRawSameSideResidualDense
import Mathlib.AlgebraicGeometry.Scheme

/-! Entire original dehomogenized u/v affine frame, with no
first or residual denominator added to the ambient source. Its actual
dense graph map factors through the closed affine quotient, with
injective pullback on affine global sections, and that quotient is
minimal among all ambient quotients through which this same map
factors. This statement is affine-local, not global graph gluing. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open AlgebraicGeometry CategoryTheory UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalRawFrameClosureRing (s : Bool) (f : Fin 4 → Bool) :=
  ActualGraphCut.Cut (wholeRawSameSideBaseDense K s f)

def originalRawFrameClosureSpec (s : Bool) (f : Fin 4 → Bool) : Scheme :=
  Spec (CommRingCat.of (OriginalRawFrameClosureRing K s f))

def originalRawFrameClosureInclusion (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K s f ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  Spec.map (CommRingCat.ofHom (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)))

def originalRawFrameDenseToClosure (s : Bool) (f : Fin 4 → Bool) :
    Spec (CommRingCat.of (OldVDenseU K)) ⟶ originalRawFrameClosureSpec K s f :=
  Spec.map (CommRingCat.ofHom (wholeRawSameSideBaseDense K s f).kerLift)

theorem originalRawFrameDenseToClosure_ambient (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K s f ≫ originalRawFrameClosureInclusion K s f =
      Spec.map (CommRingCat.ofHom (wholeRawSameSideBaseDense K s f)) := by
  have h : (wholeRawSameSideBaseDense K s f).kerLift.comp
      (ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f)) = wholeRawSameSideBaseDense K s f := by
    apply RingHom.ext
    intro a
    exact RingHom.kerLift_mk _ _
  simp only [originalRawFrameDenseToClosure, originalRawFrameClosureInclusion, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]

theorem originalRawFrameDenseToClosure_appTop (s : Bool) (f : Fin 4 → Bool) :
    (originalRawFrameDenseToClosure K s f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (OldVDenseU K))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (OriginalRawFrameClosureRing K s f))).hom ≫
        CommRingCat.ofHom (wholeRawSameSideBaseDense K s f).kerLift :=
  Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (wholeRawSameSideBaseDense K s f).kerLift)

theorem originalRawFrameDenseToClosure_appTop_injective (s : Bool) (f : Fin 4 → Bool) :
    Function.Injective (originalRawFrameDenseToClosure K s f).appTop := by
  let i := Scheme.ΓSpecIso (CommRingCat.of (OriginalRawFrameClosureRing K s f))
  let j := Scheme.ΓSpecIso (CommRingCat.of (OldVDenseU K))
  let h := (originalRawFrameDenseToClosure K s f).appTop
  let m := (wholeRawSameSideBaseDense K s f).kerLift
  intro x y hxy
  have hx : j.hom (h x) = m (i.hom x) := DFunLike.congr_fun (originalRawFrameDenseToClosure_appTop K s f) x
  have hy : j.hom (h y) = m (i.hom y) := DFunLike.congr_fun (originalRawFrameDenseToClosure_appTop K s f) y
  have hm : i.hom x = i.hom y :=
    RingHom.kerLift_injective (wholeRawSameSideBaseDense K s f) (hx.symm.trans ((congrArg j.hom hxy).trans hy))
  have hix : i.inv (i.hom x) = x := DFunLike.congr_fun i.hom_inv_id x
  have hiy : i.inv (i.hom y) = y := DFunLike.congr_fun i.hom_inv_id y
  exact hix.symm.trans ((congrArg i.inv hm).trans hiy)

theorem originalRawFrameClosure_universal (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    ∃! h : FirstOriginalReciprocalRawFour K ⧸ I →+* OriginalRawFrameClosureRing K s f,
      h.comp (Ideal.Quotient.mk I) = ActualGraphCut.cutRead (wholeRawSameSideBaseDense K s f) ∧
      (wholeRawSameSideBaseDense K s f).kerLift.comp h = g :=
  ActualGraphCut.closedFactor_to_cut_unique (wholeRawSameSideBaseDense K s f) I g hg

def originalRawFrameClosure_compare (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameClosureSpec K s f ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (ActualGraphCut.closedFactor_to_cut (wholeRawSameSideBaseDense K s f) I g hg))

theorem originalRawFrameClosure_compare_ambient (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameClosure_compare K s f I g hg ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      originalRawFrameClosureInclusion K s f := by
  simp only [originalRawFrameClosure_compare, originalRawFrameClosureInclusion,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ActualGraphCut.closedFactor_to_cut_ambient]

theorem originalRawFrameClosure_compare_dense (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameDenseToClosure K s f ≫ originalRawFrameClosure_compare K s f I g hg =
      Spec.map (CommRingCat.ofHom g) := by
  simp only [originalRawFrameClosure_compare, originalRawFrameDenseToClosure,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ActualGraphCut.closedFactor_to_cut_dense]

#print axioms originalRawFrameDenseToClosure_ambient
#print axioms originalRawFrameDenseToClosure_appTop_injective
#print axioms originalRawFrameClosure_universal
#print axioms originalRawFrameClosure_compare_ambient
#print axioms originalRawFrameClosure_compare_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
