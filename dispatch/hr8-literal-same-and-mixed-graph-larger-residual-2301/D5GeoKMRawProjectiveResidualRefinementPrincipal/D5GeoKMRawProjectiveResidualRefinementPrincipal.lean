import D5GeoKMRawProjectiveResidualRefinement

/-! The actual larger residual ambient is the principal localization
of the smaller by the product of exactly the additional coordinates.
This preserves the canonical refinement hom on the entire smaller
localization, not only selected coordinates. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u
variable (R : Type u) [CommRing R]

def residualRefinementAdditional (J J' : Finset (Fin 4)) : Local R J :=
  openRead R J (denominator R (J' \ J))

abbrev ResidualRefinementAway (J J' : Finset (Fin 4)) := Localization.Away (residualRefinementAdditional R J J')

private theorem residualRefinementAway_isLocalization (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    IsLocalization.Away (denominator R J') (ResidualRefinementAway R J J') := by
  letI : IsLocalization.Away
      ((algebraMap (MvPolynomial (Fin 4) R) (Local R J)) (denominator R (J' \ J)))
      (ResidualRefinementAway R J J') := by
    change IsLocalization.Away (residualRefinementAdditional R J J')
      (Localization.Away (residualRefinementAdditional R J J'))
    infer_instance
  rw [residualRefinement_denominator R J J' h]
  exact IsLocalization.Away.mul' (Local R J) (ResidualRefinementAway R J J')
    (denominator R J) (denominator R (J' \ J))

private theorem residualRefinementAway_powers (J' : Finset (Fin 4)) :
    (Submonoid.powers (denominator R J')).map (RingEquiv.refl (MvPolynomial (Fin 4) R)).toMonoidHom =
      Submonoid.powers (denominator R J') := by
  rw [Submonoid.map_powers]
  rfl

def residualRefinementAwayEquiv (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    ResidualRefinementAway R J J' ≃+* Local R J' := by
  letI := residualRefinementAway_isLocalization R J J' h
  exact IsLocalization.ringEquivOfRingEquiv (ResidualRefinementAway R J J') (Local R J')
    (RingEquiv.refl (MvPolynomial (Fin 4) R)) (residualRefinementAway_powers R J')

private theorem residualRefinementAwayEquiv_original (J J' : Finset (Fin 4)) (h : J ⊆ J')
    (x : MvPolynomial (Fin 4) R) :
    residualRefinementAwayEquiv R J J' h
      (algebraMap (Local R J) (ResidualRefinementAway R J J') (openRead R J x)) =
      openRead R J' x := by
  letI := residualRefinementAway_isLocalization R J J' h
  change IsLocalization.ringEquivOfRingEquiv (ResidualRefinementAway R J J') (Local R J')
    (RingEquiv.refl (MvPolynomial (Fin 4) R)) (residualRefinementAway_powers R J')
    (algebraMap (MvPolynomial (Fin 4) R) (ResidualRefinementAway R J J') x) = openRead R J' x
  exact IsLocalization.ringEquivOfRingEquiv_eq (S := ResidualRefinementAway R J J') (Q := Local R J')
    (residualRefinementAway_powers R J') x

theorem residualRefinementAwayEquiv_comp (J J' : Finset (Fin 4)) (h : J ⊆ J') :
    (residualRefinementAwayEquiv R J J' h).toRingHom.comp
      (algebraMap (Local R J) (ResidualRefinementAway R J J')) = residualRefinement R J J' h := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply RingHom.ext
  intro x
  change residualRefinementAwayEquiv R J J' h
    (algebraMap (Local R J) (ResidualRefinementAway R J J') (openRead R J x)) =
      residualRefinement R J J' h (openRead R J x)
  rw [residualRefinementAwayEquiv_original, residualRefinement_read]

#print axioms residualRefinementAwayEquiv
#print axioms residualRefinementAwayEquiv_comp

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
