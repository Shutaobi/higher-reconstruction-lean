import D5GeoKMOriginalFirstWireReciprocalActualDense
import D5GeoKMOriginalFirstWireReciprocalQuotient
import D5GeoKMGraphCutSurjectiveNormalization

/-! Identify both original raw affine graph cuts on the true first
reciprocal with the corresponding smaller first-wire graph cuts.
Surjectivity of the actual projection and the independent dense
factorizations prove these are isomorphisms on entire cuts. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalOriginalGraphIdeal_is_actual {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (p : R →+* S) (g : S →+* T) (f : R →+* T) (hp : Function.Surjective p) (hf : g.comp p = f) :
    (RingHom.ker f).map p = RingHom.ker g := by
  have h : (RingHom.ker g).comap p = RingHom.ker f :=
    (RingHom.comap_ker g p).trans (congrArg RingHom.ker hf)
  rw [← h]
  exact Ideal.map_comap_of_surjective p hp _

private def reciprocalOriginalGraphNormalization {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (p : R →+* S) (g : S →+* T) (f : R →+* T) (I : Ideal S) (hp : Function.Surjective p)
    (hf : g.comp p = f) (hI : I = RingHom.ker g) : ActualGraphCut.Cut f ≃+* S ⧸ I :=
  (ActualGraphCut.normalizedCutOfSurj_readEq p g f hp hf).trans (Ideal.quotEquivOfEq hI.symm)

private theorem reciprocalOriginalGraphNormalization_mk {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (p : R →+* S) (g : S →+* T) (f : R →+* T) (I : Ideal S) (hp : Function.Surjective p)
    (hf : g.comp p = f) (hI : I = RingHom.ker g) (a : R) :
    reciprocalOriginalGraphNormalization p g f I hp hf hI (ActualGraphCut.cutRead f a) = Ideal.Quotient.mk I (p a) := by
  rw [reciprocalOriginalGraphNormalization, RingEquiv.trans_apply, ActualGraphCut.normalizedCutOfSurj_readEq_mk]
  exact Ideal.quotEquivOfEq_mk _ _

open W4Universal UniversalResidual

variable (K : Type u) [Field K] [CharZero K]

local instance reciprocalActualRawComparisonRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalActualRawComparisonURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalActualRawComparisonVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)
local instance reciprocalActualRawComparisonDenseRing : CommRing (OldVDenseU K) :=
  inferInstanceAs (CommRing (Localization.Away (gCoeff K (MvPolynomial.X none))))

local instance reciprocalActualRawComparisonUOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalUFrameDense K f))
local instance reciprocalActualRawComparisonVOriginalCutRing (f : Fin 4 → Bool) :
    CommRing (ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f)) :=
  Ideal.Quotient.commRing (RingHom.ker (originalRawReciprocalVFrameDense K f))
local instance reciprocalActualRawComparisonUSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireUReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireUReciprocalGraphIdeal K f)
local instance reciprocalActualRawComparisonVSmallerCutRing (f : Fin 4 → Bool) :
    CommRing (FirstWireVReciprocalGraphCut K f) :=
  Ideal.Quotient.commRing (originalFirstWireVReciprocalGraphIdeal K f)

theorem originalFirstWireUReciprocalGraphIdeal_actual (f : Fin 4 → Bool) :
    originalFirstWireUReciprocalGraphIdeal K f = RingHom.ker (originalFirstWireUReciprocalActualFrameDense K f) :=
  @reciprocalOriginalGraphIdeal_is_actual
    (FirstRawReciprocalFourAmbient K) (FirstWireUReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonURing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToU K)
    (originalFirstWireUReciprocalActualFrameDense K f) (originalRawReciprocalUFrameDense K f)
    (originalRawFirstWireReciprocalProductToU_surjective K) (originalFirstWireUReciprocalActualFrameDense_factor K f)

omit [CharZero K] in
theorem originalFirstWireVReciprocalGraphIdeal_actual (f : Fin 4 → Bool) :
    originalFirstWireVReciprocalGraphIdeal K f = RingHom.ker (originalFirstWireVReciprocalActualFrameDense K f) :=
  @reciprocalOriginalGraphIdeal_is_actual
    (FirstRawReciprocalFourAmbient K) (FirstWireVReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonVRing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToV K)
    (originalFirstWireVReciprocalActualFrameDense K f) (originalRawReciprocalVFrameDense K f)
    (originalRawFirstWireReciprocalProductToV_surjective K) (originalFirstWireVReciprocalActualFrameDense_factor K f)

def originalFirstWireUActualRawCutEquiv (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (originalRawReciprocalUFrameDense K f) ≃+* FirstWireUReciprocalGraphCut K f :=
  @reciprocalOriginalGraphNormalization
    (FirstRawReciprocalFourAmbient K) (FirstWireUReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonURing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToU K)
    (originalFirstWireUReciprocalActualFrameDense K f) (originalRawReciprocalUFrameDense K f)
    (originalFirstWireUReciprocalGraphIdeal K f) (originalRawFirstWireReciprocalProductToU_surjective K)
    (originalFirstWireUReciprocalActualFrameDense_factor K f) (originalFirstWireUReciprocalGraphIdeal_actual K f)

def originalFirstWireVActualRawCutEquiv (f : Fin 4 → Bool) :
    ActualGraphCut.Cut (originalRawReciprocalVFrameDense K f) ≃+* FirstWireVReciprocalGraphCut K f :=
  @reciprocalOriginalGraphNormalization
    (FirstRawReciprocalFourAmbient K) (FirstWireVReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonVRing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToV K)
    (originalFirstWireVReciprocalActualFrameDense K f) (originalRawReciprocalVFrameDense K f)
    (originalFirstWireVReciprocalGraphIdeal K f) (originalRawFirstWireReciprocalProductToV_surjective K)
    (originalFirstWireVReciprocalActualFrameDense_factor K f) (originalFirstWireVReciprocalGraphIdeal_actual K f)

theorem originalFirstWireUActualRawCutEquiv_mk (f : Fin 4 → Bool) (a : FirstRawReciprocalFourAmbient K) :
    originalFirstWireUActualRawCutEquiv K f (ActualGraphCut.cutRead (originalRawReciprocalUFrameDense K f) a) =
      Ideal.Quotient.mk (originalFirstWireUReciprocalGraphIdeal K f)
        (originalRawFirstWireReciprocalProductToU K a) :=
  @reciprocalOriginalGraphNormalization_mk
    (FirstRawReciprocalFourAmbient K) (FirstWireUReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonURing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToU K)
    (originalFirstWireUReciprocalActualFrameDense K f) (originalRawReciprocalUFrameDense K f)
    (originalFirstWireUReciprocalGraphIdeal K f) (originalRawFirstWireReciprocalProductToU_surjective K)
    (originalFirstWireUReciprocalActualFrameDense_factor K f) (originalFirstWireUReciprocalGraphIdeal_actual K f) a

omit [CharZero K] in
theorem originalFirstWireVActualRawCutEquiv_mk (f : Fin 4 → Bool) (a : FirstRawReciprocalFourAmbient K) :
    originalFirstWireVActualRawCutEquiv K f (ActualGraphCut.cutRead (originalRawReciprocalVFrameDense K f) a) =
      Ideal.Quotient.mk (originalFirstWireVReciprocalGraphIdeal K f)
        (originalRawFirstWireReciprocalProductToV K a) :=
  @reciprocalOriginalGraphNormalization_mk
    (FirstRawReciprocalFourAmbient K) (FirstWireVReciprocalProduct K) (OldVDenseU K)
    (reciprocalActualRawComparisonRawRing K) (reciprocalActualRawComparisonVRing K)
    (reciprocalActualRawComparisonDenseRing K) (originalRawFirstWireReciprocalProductToV K)
    (originalFirstWireVReciprocalActualFrameDense K f) (originalRawReciprocalVFrameDense K f)
    (originalFirstWireVReciprocalGraphIdeal K f) (originalRawFirstWireReciprocalProductToV_surjective K)
    (originalFirstWireVReciprocalActualFrameDense_factor K f) (originalFirstWireVReciprocalGraphIdeal_actual K f) a

#print axioms originalFirstWireUReciprocalGraphIdeal_actual
#print axioms originalFirstWireVReciprocalGraphIdeal_actual
#print axioms originalFirstWireUActualRawCutEquiv_mk
#print axioms originalFirstWireVActualRawCutEquiv_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
