import D5GeoKMOriginalFirstWireReciprocalQuotient

/-! The two quotient maps read the *original* raw reciprocal
ambient polynomials compatibly in both directions. This relates the
smaller product cuts to the original first-projective switch rather
than merely proving an abstract equivalence of quotients. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalProjection_square_inv {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (d : R ≃+* R) (e : S ≃+* T) (p : R →+* S) (q : R →+* T)
    (h : q.comp d.toRingHom = e.toRingHom.comp p) :
    p.comp d.symm.toRingHom = e.symm.toRingHom.comp q := by
  apply RingHom.ext
  intro x
  apply e.injective
  have hg : q (d (d.symm x)) = e (p (d.symm x)) := DFunLike.congr_fun h (d.symm x)
  exact (hg.symm.trans (congrArg q (d.apply_symm_apply x))).trans (e.apply_symm_apply (q x)).symm

variable (K : Type u) [Field K]

local instance reciprocalRawQuotientReadsRawRing : CommRing (FirstRawReciprocalFourAmbient K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstRawProjectiveReciprocal K)
local instance reciprocalRawQuotientReadsURing : CommRing (FirstWireUReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstUReciprocal K)
local instance reciprocalRawQuotientReadsVRing : CommRing (FirstWireVReciprocalProduct K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FullFirstVReciprocal K)

theorem originalFirstWireReciprocalProduct_forward_square :
    (originalRawFirstWireReciprocalProductToV K).comp (firstRawReciprocalFourEquiv K).toRingHom =
      (originalFirstWireReciprocalPolynomialEquiv K).toRingHom.comp (originalRawFirstWireReciprocalProductToU K) := by
  rw [originalFirstWireReciprocalPolynomialEquiv_hom]
  exact originalRawFirstWire_reciprocal_product_square K

theorem originalFirstWireReciprocalProduct_backward_square :
    (originalRawFirstWireReciprocalProductToU K).comp (firstRawReciprocalFourEquiv K).symm.toRingHom =
      (originalFirstWireReciprocalPolynomialEquiv K).symm.toRingHom.comp (originalRawFirstWireReciprocalProductToV K) := by
  let d : FirstRawReciprocalFourAmbient K ≃+* FirstRawReciprocalFourAmbient K := firstRawReciprocalFourEquiv K
  let e : FirstWireUReciprocalProduct K ≃+* FirstWireVReciprocalProduct K := originalFirstWireReciprocalPolynomialEquiv K
  let p : FirstRawReciprocalFourAmbient K →+* FirstWireUReciprocalProduct K := originalRawFirstWireReciprocalProductToU K
  let q : FirstRawReciprocalFourAmbient K →+* FirstWireVReciprocalProduct K := originalRawFirstWireReciprocalProductToV K
  have h : q.comp d.toRingHom = e.toRingHom.comp p := originalFirstWireReciprocalProduct_forward_square K
  exact @reciprocalProjection_square_inv
    (FirstRawReciprocalFourAmbient K) (FirstWireUReciprocalProduct K) (FirstWireVReciprocalProduct K)
    (reciprocalRawQuotientReadsRawRing K) (reciprocalRawQuotientReadsURing K) (reciprocalRawQuotientReadsVRing K) d e p q h

variable [CharZero K]

def originalFirstWireReciprocalUFromRaw (f : Fin 4 → Bool) :
    FirstRawReciprocalFourAmbient K →+* FirstWireUReciprocalGraphCut K f :=
  (Ideal.Quotient.mk (originalFirstWireUReciprocalGraphIdeal K f)).comp (originalRawFirstWireReciprocalProductToU K)

def originalFirstWireReciprocalVFromRaw (f : Fin 4 → Bool) :
    FirstRawReciprocalFourAmbient K →+* FirstWireVReciprocalGraphCut K f :=
  (Ideal.Quotient.mk (originalFirstWireVReciprocalGraphIdeal K f)).comp (originalRawFirstWireReciprocalProductToV K)

theorem originalFirstWireReciprocalGraphEquiv_raw (f : Fin 4 → Bool) (a : FirstRawReciprocalFourAmbient K) :
    originalFirstWireReciprocalGraphEquiv K f (originalFirstWireReciprocalUFromRaw K f a) =
      originalFirstWireReciprocalVFromRaw K f (firstRawReciprocalFourEquiv K a) :=
  (originalFirstWireReciprocalGraphEquiv_mk K f (originalRawFirstWireReciprocalProductToU K a)).trans
    (congrArg (Ideal.Quotient.mk (originalFirstWireVReciprocalGraphIdeal K f))
      (DFunLike.congr_fun (originalFirstWireReciprocalProduct_forward_square K) a).symm)

theorem originalFirstWireReciprocalGraphEquiv_symm_raw (f : Fin 4 → Bool) (b : FirstRawReciprocalFourAmbient K) :
    (originalFirstWireReciprocalGraphEquiv K f).symm (originalFirstWireReciprocalVFromRaw K f b) =
      originalFirstWireReciprocalUFromRaw K f ((firstRawReciprocalFourEquiv K).symm b) :=
  (originalFirstWireReciprocalGraphEquiv_symm_mk K f (originalRawFirstWireReciprocalProductToV K b)).trans
    (congrArg (Ideal.Quotient.mk (originalFirstWireUReciprocalGraphIdeal K f))
      (DFunLike.congr_fun (originalFirstWireReciprocalProduct_backward_square K) b).symm)

#print axioms originalFirstWireReciprocalProduct_forward_square
#print axioms originalFirstWireReciprocalProduct_backward_square
#print axioms originalFirstWireReciprocalGraphEquiv_raw
#print axioms originalFirstWireReciprocalGraphEquiv_symm_raw

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
