import D5GeoKMOriginalRawUUPuNamedComplement
import D5GeoKMUniversalSixthActualReciprocalEquiv

/-! The original *combined* denominator on the named sixth ring is
either a unit (thus the actual named self-pair ring) or a power of
literal V times a unit (thus the actual reciprocal named mixed
pair ring). The isomorphisms preserve the original base arrow. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open W4Universal
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalRawUUPuNamedRing (f g : Fin 4 → Bool) := Localization.Away (originalRawUUPuNamedDen K f g)

private theorem originalRawUUPu_named_den_unit (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) :
    IsUnit (originalRawUUPuNamedDen K f g) := by
  obtain ⟨w, hw⟩ := originalRawUUPuNamedDen_power K f g
  rw [hw, (originalRawSixthBoundaryFrame_exponent_zero f).mpr h.1,
    (originalRawSixthBoundaryFrame_exponent_zero g).mpr h.2, add_zero, pow_zero, one_mul]
  exact w.isUnit

private theorem originalRawUUPu_named_V_divides (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    oldUBaseToPu K (oldUV K) ∣ originalRawUUPuNamedDen K f g := by
  have hpos : sixthActualAlternateVExponent (actualSixthRelativeFrameFlip f) +
      sixthActualAlternateVExponent (actualSixthRelativeFrameFlip g) ≠ 0 := by
    intro hz
    have hf : sixthActualAlternateVExponent (actualSixthRelativeFrameFlip f) = 0 := by omega
    have hg : sixthActualAlternateVExponent (actualSixthRelativeFrameFlip g) = 0 := by omega
    exact h ⟨(originalRawSixthBoundaryFrame_exponent_zero f).mp hf, (originalRawSixthBoundaryFrame_exponent_zero g).mp hg⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  obtain ⟨w, hw⟩ := originalRawUUPuNamedDen_power K f g
  refine ⟨(oldUBaseToPu K (oldUV K)) ^ n * (↑w : OldUPrincipal K), ?_⟩
  rw [hw, hn, pow_succ', mul_assoc]

private def originalRawUUPu_named_to_whole (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) :
    OriginalRawUUPuNamedRing K f g →+* OldUPrincipal K :=
  IsLocalization.Away.lift (S := OriginalRawUUPuNamedRing K f g)
    (g := RingHom.id (OldUPrincipal K)) (originalRawUUPuNamedDen K f g) (originalRawUUPu_named_den_unit K f g h)

private theorem originalRawUUPu_named_to_whole_base (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) (a : OldUPrincipal K) :
    originalRawUUPu_named_to_whole K f g h (algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a) = a :=
  IsLocalization.Away.lift_eq _ _ _

def originalRawUUPuNamedWholeEquiv (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) :
    OriginalRawUUPuNamedRing K f g ≃+* OldUPrincipal K := by
  let t := originalRawUUPu_named_to_whole K f g h
  let s := algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g)
  refine RingEquiv.ofRingHom t s ?_ ?_
  · apply RingHom.ext
    intro a
    exact originalRawUUPu_named_to_whole_base K f g h a
  · apply IsLocalization.ringHom_ext (Submonoid.powers (originalRawUUPuNamedDen K f g))
    apply RingHom.ext
    intro a
    change s (originalRawUUPu_named_to_whole K f g h (s a)) = s a
    rw [originalRawUUPu_named_to_whole_base]

theorem originalRawUUPuNamedWholeEquiv_base (f g : Fin 4 → Bool)
    (h : originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g) (a : OldUPrincipal K) :
    originalRawUUPuNamedWholeEquiv K f g h (algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a) = a :=
  originalRawUUPu_named_to_whole_base K f g h a

private theorem originalRawUUPu_named_den_unit_in_V (f g : Fin 4 → Bool) :
    IsUnit (oldUPrincipalVRead K (originalRawUUPuNamedDen K f g)) := by
  obtain ⟨w, hw⟩ := originalRawUUPuNamedDen_power K f g
  rw [hw, map_mul, map_pow]
  have hV : IsUnit (oldUPrincipalVRead K (oldUBaseToPu K (oldUV K))) :=
    IsLocalization.Away.algebraMap_isUnit (S := OldUPrincipalV K) (oldUBaseToPu K (oldUV K))
  exact (hV.pow _).mul (w.isUnit.map (oldUPrincipalVRead K))

private def originalRawUUPu_named_to_V (f g : Fin 4 → Bool) : OriginalRawUUPuNamedRing K f g →+* OldUPrincipalV K :=
  IsLocalization.Away.lift (S := OriginalRawUUPuNamedRing K f g)
    (g := oldUPrincipalVRead K) (originalRawUUPuNamedDen K f g) (originalRawUUPu_named_den_unit_in_V K f g)

private theorem originalRawUUPu_named_to_V_base (f g : Fin 4 → Bool) (a : OldUPrincipal K) :
    originalRawUUPu_named_to_V K f g (algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a) =
      oldUPrincipalVRead K a :=
  IsLocalization.Away.lift_eq _ _ _

private def originalRawUUPu_named_from_V (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    OldUPrincipalV K →+* OriginalRawUUPuNamedRing K f g :=
  IsLocalization.Away.lift (S := OldUPrincipalV K)
    (g := algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g)) (oldUBaseToPu K (oldUV K))
    (IsLocalization.Away.isUnit_of_dvd (S := OriginalRawUUPuNamedRing K f g) (originalRawUUPuNamedDen K f g)
      (originalRawUUPu_named_V_divides K f g h))

private theorem originalRawUUPu_named_from_V_base (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) (a : OldUPrincipal K) :
    originalRawUUPu_named_from_V K f g h (oldUPrincipalVRead K a) =
      algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a :=
  IsLocalization.Away.lift_eq _ _ _

def originalRawUUPuNamedVEquiv (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    OriginalRawUUPuNamedRing K f g ≃+* OldUPrincipalV K := by
  refine RingEquiv.ofRingHom (originalRawUUPu_named_to_V K f g) (originalRawUUPu_named_from_V K f g h) ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (oldUBaseToPu K (oldUV K)))
    apply RingHom.ext
    intro a
    change originalRawUUPu_named_to_V K f g (originalRawUUPu_named_from_V K f g h (oldUPrincipalVRead K a)) =
      oldUPrincipalVRead K a
    rw [originalRawUUPu_named_from_V_base, originalRawUUPu_named_to_V_base]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (originalRawUUPuNamedDen K f g))
    apply RingHom.ext
    intro a
    let z := algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a
    change originalRawUUPu_named_from_V K f g h (originalRawUUPu_named_to_V K f g z) = z
    rw [originalRawUUPu_named_to_V_base, originalRawUUPu_named_from_V_base]

def originalRawUUPuNamedReciprocalEquiv (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) :
    OriginalRawUUPuNamedRing K f g ≃+* OldVDenseU K :=
  (originalRawUUPuNamedVEquiv K f g h).trans (exactReciprocalSixthCommonEquiv K)

theorem originalRawUUPuNamedReciprocalEquiv_base (f g : Fin 4 → Bool)
    (h : ¬ (originalRawSixthBoundaryFrame f ∧ originalRawSixthBoundaryFrame g)) (a : OldUPrincipal K) :
    originalRawUUPuNamedReciprocalEquiv K f g h (algebraMap (OldUPrincipal K) (OriginalRawUUPuNamedRing K f g) a) =
      exactSixthVToOldVDenseU K (oldUPrincipalVRead K a) :=
  congrArg (exactSixthVToOldVDenseU K) (originalRawUUPu_named_to_V_base K f g a)

#print axioms originalRawUUPuNamedWholeEquiv_base
#print axioms originalRawUUPuNamedVEquiv
#print axioms originalRawUUPuNamedReciprocalEquiv_base

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
