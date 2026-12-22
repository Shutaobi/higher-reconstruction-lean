import HROriginalKMOriginalRawAmbientOpenRanges
import D5GeoKMUniversalOriginalRawResidualLargerFirstSquare

/-! Actual restrictions among raw before-wire ambient opens.  The
Bool records only whether the original first coefficient has been
inverted.  Residual inclusions are the real localization maps,
and the first/residual square uses the original ring equality. -/

open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientRefinement

open W4Universal RawProjectiveMixedSwitch HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMPrincipalRingScheme
universe u
variable (K : Type u) [Field K]

local instance originalRawRefineFirstRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))
local instance originalRawRefineWholeRing : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

def rawAmbientExactSpec (J : Finset (Fin 4)) : Bool → Scheme.{u}
  | false => rawAmbientResidualSpec K J
  | true => rawAmbientMixedSpec K J

def rawAmbientExactIncl (J : Finset (Fin 4)) :
    (e : Bool) → rawAmbientExactSpec K J e ⟶ rawAmbientAffineSpec K
  | false => rawAmbientResidualFst K J
  | true => rawAmbientMixedFst K J

theorem rawAmbientExactIncl_open (J : Finset (Fin 4)) (e : Bool) : IsOpenImmersion (rawAmbientExactIncl K J e) := by
  cases e
  · exact rawAmbientResidualFst_open K J
  · exact rawAmbientMixedFst_open K J

theorem rawAmbientExactIncl_mem (J : Finset (Fin 4)) (e : Bool)
    (x : PrimeSpectrum (FirstOriginalReciprocalRawFour K)) :
    x ∈ Set.range (rawAmbientExactIncl K J e).base ↔
      x ∈ PrimeSpectrum.basicOpen (denominator (FirstUProduct K) J) ∧
        (e = true → x ∈ PrimeSpectrum.basicOpen (originalRawWholeFirstRatio K)) := by
  cases e
  · change x ∈ Set.range (rawAmbientResidualFst K J).base ↔ _
    rw [rawAmbientResidualFst_range]
    simp
  · change x ∈ Set.range (rawAmbientMixedFst K J).base ↔ _
    rw [rawAmbientMixedFst_range]
    simp

def rawAmbientResidualRefine (J L : Finset (Fin 4)) (h : J ⊆ L) :
    rawAmbientResidualSpec K L ⟶ rawAmbientResidualSpec K J :=
  exactSpecMap (residualRefinement (FirstUProduct K) J L h)

def rawAmbientMixedRefine (J L : Finset (Fin 4)) (h : J ⊆ L) :
    rawAmbientMixedSpec K L ⟶ rawAmbientMixedSpec K J :=
  exactSpecMap (residualRefinement (FirstRawProjectiveReciprocal K) J L h)

theorem rawAmbientResidualRefine_reads (J L : Finset (Fin 4)) (h : J ⊆ L) :
    rawAmbientResidualRefine K J L h ≫ rawAmbientResidualFst K J = rawAmbientResidualFst K L := by
  have hr : (residualRefinement (FirstUProduct K) J L h).comp (openRead (FirstUProduct K) J) =
      openRead (FirstUProduct K) L :=
    RingHom.ext (residualRefinement_read (FirstUProduct K) J L h)
  simp only [rawAmbientResidualRefine, rawAmbientResidualFst, exactSpecMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, hr]

theorem rawAmbientMixedRefine_toResidual (J L : Finset (Fin 4)) (h : J ⊆ L) :
    rawAmbientMixedRefine K J L h ≫ rawAmbientMixedToResidual K J =
      rawAmbientMixedToResidual K L ≫ rawAmbientResidualRefine K J L h := by
  simp only [rawAmbientMixedRefine, rawAmbientMixedToResidual, rawAmbientResidualRefine, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, actualRawResidualLarger_first_ratio K J L h]

def rawAmbientExactRefine (J L : Finset (Fin 4)) (h : J ⊆ L) :
    (e E : Bool) → (e = true → E = true) →
      (rawAmbientExactSpec K L E ⟶ rawAmbientExactSpec K J e)
  | false, false, _ => rawAmbientResidualRefine K J L h
  | false, true, _ => rawAmbientMixedToResidual K L ≫ rawAmbientResidualRefine K J L h
  | true, false, he => False.elim (by cases he rfl)
  | true, true, _ => rawAmbientMixedRefine K J L h

theorem rawAmbientExactRefine_reads (J L : Finset (Fin 4)) (h : J ⊆ L) (e E : Bool)
    (he : e = true → E = true) :
    rawAmbientExactRefine K J L h e E he ≫ rawAmbientExactIncl K J e = rawAmbientExactIncl K L E := by
  cases e
  · cases E
    · exact rawAmbientResidualRefine_reads K J L h
    · change (rawAmbientMixedToResidual K L ≫ rawAmbientResidualRefine K J L h) ≫
          rawAmbientResidualFst K J = rawAmbientMixedToResidual K L ≫ rawAmbientResidualFst K L
      rw [Category.assoc, rawAmbientResidualRefine_reads]
  · cases E
    · cases he rfl
    · change rawAmbientMixedRefine K J L h ≫ (rawAmbientMixedToResidual K J ≫ rawAmbientResidualFst K J) =
          rawAmbientMixedToResidual K L ≫ rawAmbientResidualFst K L
      rw [← Category.assoc, rawAmbientMixedRefine_toResidual, Category.assoc, rawAmbientResidualRefine_reads]

#print axioms rawAmbientExactIncl_open
#print axioms rawAmbientExactIncl_mem
#print axioms rawAmbientResidualRefine_reads
#print axioms rawAmbientMixedRefine_toResidual
#print axioms rawAmbientExactRefine_reads

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalKMOriginalRawAmbientRefinement
