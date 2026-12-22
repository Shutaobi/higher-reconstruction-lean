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

open AlgebraicGeometry CategoryTheory W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

local instance originalRawFrameClosureAmbientRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

local instance originalRawFrameClosureDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

abbrev OriginalRawFrameClosureRing (s : Bool) (f : Fin 4 → Bool) :=
  FirstOriginalReciprocalRawFour K ⧸ RingHom.ker (wholeRawSameSideBaseDense K s f)

local instance originalRawFrameClosureQuotRing (s : Bool) (f : Fin 4 → Bool) :
    CommRing (OriginalRawFrameClosureRing K s f) :=
  Ideal.Quotient.commRing (RingHom.ker (wholeRawSameSideBaseDense K s f))

private def originalRawFrameClosureRead (s : Bool) (f : Fin 4 → Bool) :
    FirstOriginalReciprocalRawFour K →+* OriginalRawFrameClosureRing K s f :=
  Ideal.Quotient.mk (RingHom.ker (wholeRawSameSideBaseDense K s f))

private def originalRawFrameClosureDenseRead (s : Bool) (f : Fin 4 → Bool) :
    OriginalRawFrameClosureRing K s f →+* OldVDenseU K :=
  RingHom.kerLift (wholeRawSameSideBaseDense K s f)

def originalRawFrameClosureSpec (s : Bool) (f : Fin 4 → Bool) : Scheme :=
  Spec (CommRingCat.of (OriginalRawFrameClosureRing K s f))

def originalRawFrameClosureInclusion (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameClosureSpec K s f ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K)) :=
  Spec.map (CommRingCat.ofHom (originalRawFrameClosureRead K s f))

def originalRawFrameDenseToClosure (s : Bool) (f : Fin 4 → Bool) :
    Spec (CommRingCat.of (OldVDenseU K)) ⟶ originalRawFrameClosureSpec K s f :=
  Spec.map (CommRingCat.ofHom (originalRawFrameClosureDenseRead K s f))

theorem originalRawFrameDenseToClosure_ambient (s : Bool) (f : Fin 4 → Bool) :
    originalRawFrameDenseToClosure K s f ≫ originalRawFrameClosureInclusion K s f =
      Spec.map (CommRingCat.ofHom (wholeRawSameSideBaseDense K s f)) := by
  have h : (originalRawFrameClosureDenseRead K s f).comp
      (originalRawFrameClosureRead K s f) = wholeRawSameSideBaseDense K s f := by
    apply RingHom.ext
    intro a
    exact RingHom.kerLift_mk (wholeRawSameSideBaseDense K s f) a
  simp only [originalRawFrameDenseToClosure, originalRawFrameClosureInclusion, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, h]

theorem originalRawFrameDenseToClosure_appTop (s : Bool) (f : Fin 4 → Bool) :
    (originalRawFrameDenseToClosure K s f).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (OldVDenseU K))).hom =
      (Scheme.ΓSpecIso (CommRingCat.of (OriginalRawFrameClosureRing K s f))).hom ≫
        CommRingCat.ofHom (originalRawFrameClosureDenseRead K s f) :=
  Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (originalRawFrameClosureDenseRead K s f))

theorem originalRawFrameDenseToClosure_appTop_injective (s : Bool) (f : Fin 4 → Bool) :
    Function.Injective (originalRawFrameDenseToClosure K s f).appTop := by
  let i := Scheme.ΓSpecIso (CommRingCat.of (OriginalRawFrameClosureRing K s f))
  let j := Scheme.ΓSpecIso (CommRingCat.of (OldVDenseU K))
  let h := (originalRawFrameDenseToClosure K s f).appTop
  let m := (originalRawFrameClosureDenseRead K s f)
  intro x y hxy
  have hx : j.hom (h x) = m (i.hom x) :=
    congrArg (fun q : Γ(originalRawFrameClosureSpec K s f, ⊤) ⟶ CommRingCat.of (OldVDenseU K) => q x)
      (originalRawFrameDenseToClosure_appTop K s f)
  have hy : j.hom (h y) = m (i.hom y) :=
    congrArg (fun q : Γ(originalRawFrameClosureSpec K s f, ⊤) ⟶ CommRingCat.of (OldVDenseU K) => q y)
      (originalRawFrameDenseToClosure_appTop K s f)
  have hm : i.hom x = i.hom y :=
    RingHom.kerLift_injective (wholeRawSameSideBaseDense K s f) (hx.symm.trans ((congrArg j.hom hxy).trans hy))
  have hix : i.inv (i.hom x) = x :=
    congrArg (fun q : Γ(originalRawFrameClosureSpec K s f, ⊤) ⟶ Γ(originalRawFrameClosureSpec K s f, ⊤) => q x)
      i.hom_inv_id
  have hiy : i.inv (i.hom y) = y :=
    congrArg (fun q : Γ(originalRawFrameClosureSpec K s f, ⊤) ⟶ Γ(originalRawFrameClosureSpec K s f, ⊤) => q y)
      i.hom_inv_id
  exact hix.symm.trans ((congrArg i.inv hm).trans hiy)

theorem originalRawFrameClosure_universal (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    ∃! h : FirstOriginalReciprocalRawFour K ⧸ I →+* OriginalRawFrameClosureRing K s f,
      h.comp (Ideal.Quotient.mk I) = originalRawFrameClosureRead K s f ∧
      (originalRawFrameClosureDenseRead K s f).comp h = g :=
  ActualGraphCut.closedFactor_to_cut_unique (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
    (wholeRawSameSideBaseDense K s f) I g hg

def originalRawFrameClosure_compare (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameClosureSpec K s f ⟶ Spec (CommRingCat.of (FirstOriginalReciprocalRawFour K ⧸ I)) :=
  Spec.map (CommRingCat.ofHom (ActualGraphCut.closedFactor_to_cut (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
    (wholeRawSameSideBaseDense K s f) I g hg))

theorem originalRawFrameClosure_compare_ambient (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameClosure_compare K s f I g hg ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) =
      originalRawFrameClosureInclusion K s f := by
  have ha : (ActualGraphCut.closedFactor_to_cut (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
      (wholeRawSameSideBaseDense K s f) I g hg).comp (Ideal.Quotient.mk I) =
        originalRawFrameClosureRead K s f :=
    ActualGraphCut.closedFactor_to_cut_ambient (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
      (wholeRawSameSideBaseDense K s f) I g hg
  simp only [originalRawFrameClosure_compare, originalRawFrameClosureInclusion,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ha]

theorem originalRawFrameClosure_compare_dense (s : Bool) (f : Fin 4 → Bool)
    (I : Ideal (FirstOriginalReciprocalRawFour K)) (g : FirstOriginalReciprocalRawFour K ⧸ I →+* OldVDenseU K)
    (hg : g.comp (Ideal.Quotient.mk I) = wholeRawSameSideBaseDense K s f) :
    originalRawFrameDenseToClosure K s f ≫ originalRawFrameClosure_compare K s f I g hg =
      Spec.map (CommRingCat.ofHom g) := by
  have hd : (originalRawFrameClosureDenseRead K s f).comp
    (ActualGraphCut.closedFactor_to_cut (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
      (wholeRawSameSideBaseDense K s f) I g hg) = g :=
    ActualGraphCut.closedFactor_to_cut_dense (A := FirstOriginalReciprocalRawFour K) (T := OldVDenseU K)
      (wholeRawSameSideBaseDense K s f) I g hg
  simp only [originalRawFrameClosure_compare, originalRawFrameDenseToClosure,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hd]

#print axioms originalRawFrameDenseToClosure_ambient
#print axioms originalRawFrameDenseToClosure_appTop_injective
#print axioms originalRawFrameClosure_universal
#print axioms originalRawFrameClosure_compare_ambient
#print axioms originalRawFrameClosure_compare_dense

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
