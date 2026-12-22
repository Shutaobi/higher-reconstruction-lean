import D5GeoKMUniversalFirstFullWireOverlapMaps

/-! The actual first wire cuts glue across their entire projective
intersection. The inverse check is made on both full localized rings,
with the same scalar, X̂,Ŷ,Ẑ and all five ordered root generators.
Only U and V are required to be units. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
universe u v
variable (K : Type u) [Field K]

private theorem firstFullWireRaw_ext {R : Type v} [CommRing R] (f g : FirstUProduct K →+* R)
    (hScalar : ∀ a : K, f (MvPolynomial.C (MvPolynomial.C a)) = g (MvPolynomial.C (MvPolynomial.C a)))
    (hRatio : f (firstFullWireRatio K) = g (firstFullWireRatio K))
    (hZ : f (MvPolynomial.C (oldUZ K)) = g (MvPolynomial.C (oldUZ K)))
    (hRoot : ∀ j : Fin 5, f (MvPolynomial.C (oldURoot K j)) = g (MvPolynomial.C (oldURoot K j)))
    (hXY : ∀ j : Bool, f (MvPolynomial.X j) = g (MvPolynomial.X j)) : f = g := by
  have hCoeff : f.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) =
      g.comp (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
    apply MvPolynomial.ringHom_ext
    · exact hScalar
    · intro j
      cases j with
      | v => exact hRatio
      | z => exact hZ
      | root k => exact hRoot k
  apply MvPolynomial.ringHom_ext
  · intro a
    exact DFunLike.congr_fun hCoeff a
  · exact hXY

private theorem fullFirstU_roundtrip_ambient :
    (fullFirstVToU K).comp ((fullFirstUToV K).comp (fullFirstURawRead K)) =
      fullFirstURawRead K := by
  apply firstFullWireRaw_ext K
  · intro a
    change fullFirstVToU K (fullFirstUToV K (fullFirstURawRead K
      (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [fullFirstUToV_scalar, fullFirstVToU_scalar]
  · change fullFirstVToU K (fullFirstUToV K (fullFirstURawRead K
      (firstFullWireRatio K))) = _
    rw [fullFirstUToV_ratio, fullFirstVToU_inverse]
  · change fullFirstVToU K (fullFirstUToV K (fullFirstURawRead K
      (MvPolynomial.C (oldUZ K)))) = _
    rw [fullFirstUToV_Z, fullFirstVToU_Z]
  · intro j
    change fullFirstVToU K (fullFirstUToV K (fullFirstURawRead K
      (MvPolynomial.C (oldURoot K j)))) = _
    rw [fullFirstUToV_root, fullFirstVToU_root]
  · intro j
    change fullFirstVToU K (fullFirstUToV K (fullFirstURawRead K (MvPolynomial.X j))) = _
    rw [fullFirstUToV_X, fullFirstVToU_X]

theorem fullFirstU_roundtrip :
    (fullFirstVToU K).comp (fullFirstUToV K) = RingHom.id (FullFirstUReciprocal K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fullFirstURatio K))
  apply Ideal.Quotient.ringHom_ext
  exact fullFirstU_roundtrip_ambient K

private theorem fullFirstV_roundtrip_ambient :
    (fullFirstUToV K).comp ((fullFirstVToU K).comp (fullFirstVRawRead K)) =
      fullFirstVRawRead K := by
  apply firstFullWireRaw_ext K
  · intro a
    change fullFirstUToV K (fullFirstVToU K (fullFirstVRawRead K
      (MvPolynomial.C (MvPolynomial.C a)))) = _
    rw [fullFirstVToU_scalar, fullFirstUToV_scalar]
  · change fullFirstUToV K (fullFirstVToU K (fullFirstVRawRead K
      (firstFullWireRatio K))) = _
    rw [fullFirstVToU_ratio, fullFirstUToV_inverse]
  · change fullFirstUToV K (fullFirstVToU K (fullFirstVRawRead K
      (MvPolynomial.C (oldUZ K)))) = _
    rw [fullFirstVToU_Z, fullFirstUToV_Z]
  · intro j
    change fullFirstUToV K (fullFirstVToU K (fullFirstVRawRead K
      (MvPolynomial.C (oldURoot K j)))) = _
    rw [fullFirstVToU_root, fullFirstUToV_root]
  · intro j
    change fullFirstUToV K (fullFirstVToU K (fullFirstVRawRead K (MvPolynomial.X j))) = _
    rw [fullFirstVToU_X, fullFirstUToV_X]

theorem fullFirstV_roundtrip :
    (fullFirstUToV K).comp (fullFirstVToU K) = RingHom.id (FullFirstVReciprocal K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (fullFirstVRatio K))
  apply Ideal.Quotient.ringHom_ext
  exact fullFirstV_roundtrip_ambient K

/-- The full original first-projective overlap, with no second-stage
Cartan denominator inverted in the definition of either side. -/
def actualFirstFullWireOverlapEquiv : FullFirstUReciprocal K ≃+* FullFirstVReciprocal K :=
  RingEquiv.ofRingHom (fullFirstUToV K) (fullFirstVToU K)
    (fullFirstV_roundtrip K) (fullFirstU_roundtrip K)

theorem actualFirstFullWireOverlapEquiv_ratio :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (firstFullWireRatio K)) =
      fullFirstVInverse K :=
  fullFirstUToV_ratio K

theorem actualFirstFullWireOverlapEquiv_scalar (a : K) :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (MvPolynomial.C a))) =
      fullFirstVRawRead K (MvPolynomial.C (MvPolynomial.C a)) :=
  fullFirstUToV_scalar K a

theorem actualFirstFullWireOverlapEquiv_Z :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldUZ K))) =
      fullFirstVRawRead K (MvPolynomial.C (oldUZ K)) :=
  fullFirstUToV_Z K

theorem actualFirstFullWireOverlapEquiv_root (j : Fin 5) :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.C (oldURoot K j))) =
      fullFirstVRawRead K (MvPolynomial.C (oldURoot K j)) :=
  fullFirstUToV_root K j

theorem actualFirstFullWireOverlapEquiv_XY (j : Bool) :
    actualFirstFullWireOverlapEquiv K (fullFirstURawRead K (MvPolynomial.X j)) =
      fullFirstVRawRead K (MvPolynomial.X j) :=
  fullFirstUToV_X K j

#print axioms fullFirstU_roundtrip
#print axioms fullFirstV_roundtrip
#print axioms actualFirstFullWireOverlapEquiv
#print axioms actualFirstFullWireOverlapEquiv_ratio
#print axioms actualFirstFullWireOverlapEquiv_scalar
#print axioms actualFirstFullWireOverlapEquiv_Z
#print axioms actualFirstFullWireOverlapEquiv_root
#print axioms actualFirstFullWireOverlapEquiv_XY

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
