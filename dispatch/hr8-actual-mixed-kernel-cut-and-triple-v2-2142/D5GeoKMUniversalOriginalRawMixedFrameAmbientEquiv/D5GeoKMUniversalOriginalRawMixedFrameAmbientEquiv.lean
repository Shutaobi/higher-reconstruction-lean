import D5GeoKMRawProjectiveMixedLocalizationSwitch
import D5GeoKMUniversalOriginalRawMixedFrameSwitch

/-! The two actual raw mixed coordinate moves are involutions on the
same localized original projective ambient. Their already proved
commutation gives an actual mixed ambient equivalence with no
unchecked inverse and no extra inverted coordinate. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u
variable (R : Type u) [CommRing R]

private theorem partialSwitch_inverse_if_flipped (J L : Finset (Fin 4)) (j : Fin 4)
    (hL : j ∈ L) (hJ : j ∈ J) :
    partialSwitch R J L (inverseCoordinate R J j) = coordinate R J j := by
  let F := partialSwitch R J L
  have h := congrArg F (coordinate_mul_inverse R J j hJ)
  change partialSwitch R J L (coordinate R J j * inverseCoordinate R J j) = partialSwitch R J L 1 at h
  rw [map_mul, map_one, partialSwitch_coordinate, if_pos hL] at h
  have hi : inverseCoordinate R J j * coordinate R J j = 1 :=
    (mul_comm _ _).trans (coordinate_mul_inverse R J j hJ)
  exact (isUnit_of_mul_eq_one _ _ hi).mul_left_cancel (h.trans hi.symm)

theorem partialSwitch_involutive (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (partialSwitch R J L).comp (partialSwitch R J L) = RingHom.id (Local R J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change partialSwitch R J L (partialSwitch R J L (openRead R J (MvPolynomial.C a))) =
      openRead R J (MvPolynomial.C a)
    rw [partialSwitch_C, partialSwitch_C]
  · intro j
    change partialSwitch R J L (partialSwitch R J L (coordinate R J j)) = coordinate R J j
    rw [partialSwitch_coordinate]
    by_cases hj : j ∈ L
    · rw [if_pos hj, partialSwitch_inverse_if_flipped R J L j hj (hL hj)]
    · rw [if_neg hj, partialSwitch_coordinate, if_neg hj]

theorem coefficientChange_involutive (α : R →+* R) (hα : α.comp α = RingHom.id R) (J : Finset (Fin 4)) :
    (coefficientChange R α J).comp (coefficientChange R α J) = RingHom.id (Local R J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change coefficientChange R α J (coefficientChange R α J (openRead R J (MvPolynomial.C a))) =
      openRead R J (MvPolynomial.C a)
    rw [coefficientChange_C, coefficientChange_C]
    exact congrArg (fun x => openRead R J (MvPolynomial.C x)) (DFunLike.congr_fun hα a)
  · intro j
    change coefficientChange R α J (coefficientChange R α J (coordinate R J j)) = coordinate R J j
    rw [coefficientChange_coordinate, coefficientChange_coordinate]

private theorem commuting_involutions_comp {A : Type u} [CommRing A] (F G : A →+* A)
    (hFG : F.comp G = G.comp F) (hF : F.comp F = RingHom.id A) (hG : G.comp G = RingHom.id A) :
    (F.comp G).comp (F.comp G) = RingHom.id A := by
  apply RingHom.ext
  intro a
  change F (G (F (G a))) = a
  have h := DFunLike.congr_fun hFG (G a)
  change F (G (G a)) = G (F (G a)) at h
  rw [← h]
  have h' : G (G a) = a := DFunLike.congr_fun hG a
  rw [h']
  exact DFunLike.congr_fun hF a

def mixedEquiv (α : R →+* R) (hα : α.comp α = RingHom.id R)
    (J L : Finset (Fin 4)) (hL : L ⊆ J) : Local R J ≃+* Local R J := by
  let F := coefficientChange R α J
  let G := partialSwitch R J L
  have hi := commuting_involutions_comp F G (coefficientChange_partialSwitch_commute R α J L hL)
    (coefficientChange_involutive R α hα J) (partialSwitch_involutive R J L hL)
  exact RingEquiv.ofRingHom (F.comp G) (F.comp G) hi hi

theorem mixedEquiv_toRingHom (α : R →+* R) (hα : α.comp α = RingHom.id R)
    (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (mixedEquiv R α hα J L hL).toRingHom =
      (coefficientChange R α J).comp (partialSwitch R J L) := rfl

#print axioms partialSwitch_involutive
#print axioms coefficientChange_involutive
#print axioms mixedEquiv_toRingHom

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

open RawProjectiveMixedSwitch
universe u
variable (K : Type u) [Field K]

local instance actualRawMixedEquivBaseRing : CommRing (FirstRawProjectiveReciprocal K) :=
  inferInstanceAs (CommRing (Localization.Away (firstFullWireRatio K)))

def actualRawMixedAmbientEquiv (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    ActualRawMixedFrameAmbient K J ≃+* ActualRawMixedFrameAmbient K J :=
  mixedEquiv (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K)
    (firstRawProjectiveFlip_roundtrip K) J L hL

theorem actualRawMixedAmbientEquiv_toRingHom (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (actualRawMixedAmbientEquiv K J L hL).toRingHom =
      (coefficientChange (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K) J).comp
        (partialSwitch (FirstRawProjectiveReciprocal K) J L) :=
  mixedEquiv_toRingHom (FirstRawProjectiveReciprocal K) (firstRawProjectiveFlip K)
    (firstRawProjectiveFlip_roundtrip K) J L hL

#print axioms actualRawMixedAmbientEquiv_toRingHom

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
