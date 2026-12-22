import D5GeoKMRawProjectiveResidualCoefficientMap

/-! A coefficient equivalence on the same localized residual ambient.
The two inverse maps are the exact coefficient-change maps, not
arbitrary localization isomorphisms or extra coefficient inversions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch

universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]

private theorem residualCoefficientEquiv_cancel (e : R ≃+* S) (J : Finset (Fin 4)) :
    (residualCoefficientMap S R e.symm.toRingHom J).comp
      (residualCoefficientMap R S e.toRingHom J) = RingHom.id (Local R J) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (denominator R J))
  apply MvPolynomial.ringHom_ext
  · intro a
    change residualCoefficientMap S R e.symm.toRingHom J
      (residualCoefficientMap R S e.toRingHom J (openRead R J (MvPolynomial.C a))) =
        openRead R J (MvPolynomial.C a)
    rw [residualCoefficientMap_read, MvPolynomial.map_C,
      residualCoefficientMap_read, MvPolynomial.map_C]
    exact congrArg (fun x => openRead R J (MvPolynomial.C x)) (e.symm_apply_apply a)
  · intro j
    change residualCoefficientMap S R e.symm.toRingHom J
      (residualCoefficientMap R S e.toRingHom J (coordinate R J j)) = coordinate R J j
    rw [residualCoefficientMap_coordinate, residualCoefficientMap_coordinate]

def residualCoefficientEquiv (e : R ≃+* S) (J : Finset (Fin 4)) : Local R J ≃+* Local S J where
  toFun := residualCoefficientMap R S e.toRingHom J
  invFun := residualCoefficientMap S R e.symm.toRingHom J
  left_inv := fun x => DFunLike.congr_fun (residualCoefficientEquiv_cancel e J) x
  right_inv := fun x => DFunLike.congr_fun (residualCoefficientEquiv_cancel e.symm J) x
  map_mul' := map_mul (residualCoefficientMap R S e.toRingHom J)
  map_add' := map_add (residualCoefficientMap R S e.toRingHom J)

theorem residualCoefficientEquiv_forward (e : R ≃+* S) (J : Finset (Fin 4)) :
    (residualCoefficientEquiv e J).toRingHom = residualCoefficientMap R S e.toRingHom J := by
  ext x
  rfl

theorem residualCoefficientEquiv_raw (e : R ≃+* S) (J : Finset (Fin 4))
    (a : MvPolynomial (Fin 4) R) :
    residualCoefficientEquiv e J (openRead R J a) =
      openRead S J (MvPolynomial.map e.toRingHom a) :=
  residualCoefficientMap_read R S e.toRingHom J a

theorem residualCoefficientEquiv_same_switch (e : R ≃+* S) (J L : Finset (Fin 4)) (hL : L ⊆ J) :
    (residualCoefficientEquiv e J).toRingHom.comp (partialSwitch R J L) =
      (partialSwitch S J L).comp (residualCoefficientEquiv e J).toRingHom := by
  rw [residualCoefficientEquiv_forward]
  exact residualCoefficientMap_same_switch R S e.toRingHom J L hL

#print axioms residualCoefficientEquiv
#print axioms residualCoefficientEquiv_raw
#print axioms residualCoefficientEquiv_same_switch
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.RawProjectiveMixedSwitch
