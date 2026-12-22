import D5GeoKMUniversalFirstActualVBOpenSaturation

/-! Affine residual pivot read in the actual first v incidence cut,
not a substituted coefficient chart. The closed affine graph kernel
is unchanged on the genuine B P_v dense open. On that open the first
ratio graph and the residual ratio graph are the original ones. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev FirstVResidualAmbient := MvPolynomial (Fin 4) (FirstVProductCut K)

def firstVResidualAmbientToOld : FirstVResidualAmbient K →+* ResidualAmbient K :=
  MvPolynomial.map (actualFirstVCutEquiv K).toRingHom

def firstVResidualAmbientFromOld : ResidualAmbient K →+* FirstVResidualAmbient K :=
  MvPolynomial.map (actualFirstVCutEquiv K).symm.toRingHom

private theorem firstVResidualAmbient_old_roundtrip :
    (firstVResidualAmbientToOld K).comp (firstVResidualAmbientFromOld K) = RingHom.id (ResidualAmbient K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map (actualFirstVCutEquiv K).toRingHom
      (MvPolynomial.map (actualFirstVCutEquiv K).symm.toRingHom (MvPolynomial.C a)) = MvPolynomial.C a
    rw [MvPolynomial.map_C, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C ((actualFirstVCutEquiv K).apply_symm_apply a)
  · intro j
    change MvPolynomial.map (actualFirstVCutEquiv K).toRingHom
      (MvPolynomial.map (actualFirstVCutEquiv K).symm.toRingHom (MvPolynomial.X j)) = MvPolynomial.X j
    rw [MvPolynomial.map_X, MvPolynomial.map_X]

private theorem firstVResidualAmbient_wire_roundtrip :
    (firstVResidualAmbientFromOld K).comp (firstVResidualAmbientToOld K) =
      RingHom.id (FirstVResidualAmbient K) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change MvPolynomial.map (actualFirstVCutEquiv K).symm.toRingHom
      (MvPolynomial.map (actualFirstVCutEquiv K).toRingHom (MvPolynomial.C a)) = MvPolynomial.C a
    rw [MvPolynomial.map_C, MvPolynomial.map_C]
    exact congrArg MvPolynomial.C ((actualFirstVCutEquiv K).symm_apply_apply a)
  · intro j
    change MvPolynomial.map (actualFirstVCutEquiv K).symm.toRingHom
      (MvPolynomial.map (actualFirstVCutEquiv K).toRingHom (MvPolynomial.X j)) = MvPolynomial.X j
    rw [MvPolynomial.map_X, MvPolynomial.map_X]

def firstVResidualAmbientEquiv : FirstVResidualAmbient K ≃+* ResidualAmbient K :=
  RingEquiv.ofRingHom (firstVResidualAmbientToOld K) (firstVResidualAmbientFromOld K)
    (firstVResidualAmbient_old_roundtrip K) (firstVResidualAmbient_wire_roundtrip K)

def firstVOriginalFullPivotRead (r : Fin 5) : FirstVResidualAmbient K →+* EAt K r :=
  (ambientResidualRead K r).comp (firstVResidualAmbientEquiv K).toRingHom

theorem firstVOriginalFullPivotRead_original_base (r : Fin 5) (a : FirstUProduct K) :
    firstVOriginalFullPivotRead K r (MvPolynomial.C (firstVProductCutRead K a)) =
      oldToResidual K r (firstVRawToOldV K a) := by
  change ambientResidualRead K r (MvPolynomial.map (actualFirstVCutEquiv K).toRingHom
    (MvPolynomial.C (firstVProductCutRead K a))) = _
  rw [MvPolynomial.map_C, ambientResidualRead_C]
  change oldToResidual K r (firstVProductCutToChart K (firstVProductCutRead K a)) = _
  rw [firstVProductCutToChart_read]

theorem firstVOriginalFullPivotRead_surjective (r : Fin 5) :
    Function.Surjective (firstVOriginalFullPivotRead K r) :=
  (ambientResidual_surjective K r).comp (firstVResidualAmbientEquiv K).surjective

def firstVOriginalBPvGraphRead (r : Fin 5) : FirstVResidualAmbient K →+* FirstVPivotBPv K r :=
  (firstVPivotBPvRead K r).comp (firstVOriginalFullPivotRead K r)

theorem firstVOriginalBPvGraph_kernel (r : Fin 5) :
    RingHom.ker (firstVOriginalBPvGraphRead K r) = RingHom.ker (firstVOriginalFullPivotRead K r) := by
  ext z
  change firstVPivotBPvRead K r (firstVOriginalFullPivotRead K r z) = 0 ↔
    firstVOriginalFullPivotRead K r z = 0
  constructor
  · intro h
    apply firstVPivotBPvRead_injective K r
    rwa [map_zero]
  · intro h
    rw [h, map_zero]

#print axioms firstVResidualAmbientEquiv
#print axioms firstVOriginalFullPivotRead_original_base
#print axioms firstVOriginalFullPivotRead_surjective
#print axioms firstVOriginalBPvGraph_kernel

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
