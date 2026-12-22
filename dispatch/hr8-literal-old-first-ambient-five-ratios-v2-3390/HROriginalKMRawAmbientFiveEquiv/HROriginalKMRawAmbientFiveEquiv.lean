import HROriginalKMRawAmbientFiveCoords

/-! The above literal marked polynomial coordinates are inverse.
In particular no arbitrary reindexing of the original projective
atlas or displacement of its contraction coordinates is used. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveEquiv
open HROriginalWireBase HROriginalKMRawOriginalBaseOverlap HROriginalKMOriginalRawAmbientOverPolynomial HROriginalRawAmbientFiveCoords
universe u
variable (K : Type u) [Field K]
local instance publishedFiveBeforeAmbient : CommRing (FirstOriginalReciprocalRawFour K) :=
  MvPolynomial.instCommRingMvPolynomial (σ := Fin 4) (R := FirstUProduct K)

private theorem markedFiveReverse_coeffInAmbient :
    (markedFiveReverseBase K).comp (coeffInAmbient K) =
      (MvPolynomial.C : Raw K →+* RawMarkedFive K).comp (MvPolynomial.C : Coeff K →+* Raw K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change markedFiveReverseBase K (coeffInAmbient K (MvPolynomial.C k)) = _
    rw [coeffInAmbient, MvPolynomial.eval₂Hom_C, markedFiveReverseBase_C]
    rfl
  · intro j
    rcases j with _ | j
    · change markedFiveReverseBase K (coeffInAmbient K (z K)) = _
      have h : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
      rw [h, markedFiveReverseBase_Z]
      rfl
    · change markedFiveReverseBase K (coeffInAmbient K (root K j)) = _
      have h : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
      rw [h, markedFiveReverseBase_root]
      rfl

private theorem markedFiveReverse_rawInAmbient :
    (markedFiveReverseXY K).comp (rawInAmbient K) = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change markedFiveReverseXY K (rawInAmbient K (MvPolynomial.C a)) = MvPolynomial.C (MvPolynomial.C a)
    rw [rawInAmbient, MvPolynomial.map_C, markedFiveReverseXY_C]
    exact DFunLike.congr_fun (markedFiveReverse_coeffInAmbient K) a
  · intro j
    change markedFiveReverseXY K (rawInAmbient K (MvPolynomial.X j)) = MvPolynomial.C (MvPolynomial.X j)
    rw [rawInAmbient, MvPolynomial.map_X, markedFiveReverseXY_X]

theorem markedFiveReverse_base (p : Raw K) :
    markedFiveReverse K (originalRawAmbientBaseRead K p) = MvPolynomial.C p := by
  change markedFiveReverse K (MvPolynomial.C (rawInAmbient K p)) = _
  rw [markedFiveReverse_C]
  exact DFunLike.congr_fun (markedFiveReverse_rawInAmbient K) p

private theorem markedFiveReverse_forward :
    (markedFiveReverse K).comp (markedFiveForward K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro p
    change markedFiveReverse K (markedFiveForward K (MvPolynomial.C p)) = MvPolynomial.C p
    rw [markedFiveForward_C, markedFiveReverse_base]
  · intro j
    cases j with
    | none =>
      change markedFiveReverse K (markedFiveForward K (MvPolynomial.X none)) = MvPolynomial.X none
      rw [markedFiveForward_first, markedFiveReverse_first]
    | some i =>
      change markedFiveReverse K (markedFiveForward K (MvPolynomial.X (some i))) = MvPolynomial.X (some i)
      rw [markedFiveForward_residual, markedFiveReverse_residual]

private theorem markedFiveForward_reverseBase :
    (markedFiveForward K).comp (markedFiveReverseBase K) =
      (MvPolynomial.C : FirstUProduct K →+* FirstOriginalReciprocalRawFour K).comp
        (MvPolynomial.C : OldUBase K →+* FirstUProduct K) := by
  apply MvPolynomial.ringHom_ext
  · intro k
    change markedFiveForward K (markedFiveReverseBase K (MvPolynomial.C k)) = MvPolynomial.C (MvPolynomial.C (MvPolynomial.C k))
    rw [markedFiveReverseBase_C, markedFiveForward_C]
    change MvPolynomial.C (rawInAmbient K (MvPolynomial.C (MvPolynomial.C k))) = _
    rw [rawInAmbient, MvPolynomial.map_C, coeffInAmbient, MvPolynomial.eval₂Hom_C]
  · intro a
    cases a with
    | v =>
      change markedFiveForward K (markedFiveReverseBase K (oldUV K)) = _
      rw [markedFiveReverseBase_first, markedFiveForward_first]
      rfl
    | z =>
      change markedFiveForward K (markedFiveReverseBase K (oldUZ K)) = MvPolynomial.C (MvPolynomial.C (oldUZ K))
      rw [markedFiveReverseBase_Z, markedFiveForward_C]
      change MvPolynomial.C (rawInAmbient K (MvPolynomial.C (z K))) = _
      have h : coeffInAmbient K (z K) = oldUZ K := MvPolynomial.eval₂Hom_X' _ _ _
      rw [rawInAmbient, MvPolynomial.map_C, h]
    | root j =>
      change markedFiveForward K (markedFiveReverseBase K (oldURoot K j)) = MvPolynomial.C (MvPolynomial.C (oldURoot K j))
      rw [markedFiveReverseBase_root, markedFiveForward_C]
      change MvPolynomial.C (rawInAmbient K (MvPolynomial.C (root K j))) = _
      have h : coeffInAmbient K (root K j) = oldURoot K j := MvPolynomial.eval₂Hom_X' _ _ _
      rw [rawInAmbient, MvPolynomial.map_C, h]

private theorem markedFiveForward_reverseXY :
    (markedFiveForward K).comp (markedFiveReverseXY K) = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change markedFiveForward K (markedFiveReverseXY K (MvPolynomial.C a)) = MvPolynomial.C (MvPolynomial.C a)
    rw [markedFiveReverseXY_C]
    exact DFunLike.congr_fun (markedFiveForward_reverseBase K) a
  · intro j
    change markedFiveForward K (markedFiveReverseXY K (MvPolynomial.X j)) = MvPolynomial.C (MvPolynomial.X j)
    rw [markedFiveReverseXY_X, markedFiveForward_C]
    change MvPolynomial.C (rawInAmbient K (MvPolynomial.X j)) = _
    rw [rawInAmbient, MvPolynomial.map_X]

private theorem markedFiveForward_reverse :
    (markedFiveForward K).comp (markedFiveReverse K) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change markedFiveForward K (markedFiveReverse K (MvPolynomial.C a)) = MvPolynomial.C a
    rw [markedFiveReverse_C]
    exact DFunLike.congr_fun (markedFiveForward_reverseXY K) a
  · intro i
    change markedFiveForward K (markedFiveReverse K (MvPolynomial.X i)) = MvPolynomial.X i
    rw [markedFiveReverse_residual, markedFiveForward_residual]

def originalRawAmbientMarkedFiveEquiv : RawMarkedFive K ≃+* FirstOriginalReciprocalRawFour K :=
  RingEquiv.ofRingHom (markedFiveForward K) (markedFiveReverse K)
    (markedFiveForward_reverse K) (markedFiveReverse_forward K)

theorem originalRawAmbientMarkedFive_base (p : Raw K) :
    originalRawAmbientMarkedFiveEquiv K (MvPolynomial.C p) = originalRawAmbientBaseRead K p :=
  markedFiveForward_C K p

theorem originalRawAmbientMarkedFive_first :
    originalRawAmbientMarkedFiveEquiv K (MvPolynomial.X none) = firstRatioInPublishedRaw K :=
  markedFiveForward_first K

theorem originalRawAmbientMarkedFive_residual (j : Fin 4) :
    originalRawAmbientMarkedFiveEquiv K (MvPolynomial.X (some j)) = MvPolynomial.X j :=
  markedFiveForward_residual K j

#print axioms markedFiveReverse_base
#print axioms originalRawAmbientMarkedFive_base
#print axioms originalRawAmbientMarkedFive_first
#print axioms originalRawAmbientMarkedFive_residual
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalRawAmbientFiveEquiv
