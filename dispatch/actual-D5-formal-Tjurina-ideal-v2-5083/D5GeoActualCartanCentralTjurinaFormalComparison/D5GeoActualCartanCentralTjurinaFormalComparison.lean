import D5GeoActualCartanCentralTjurinaFormalIdealTail

/-! Polynomial and formal Tjurina quotients for the very same
central equation, with both literal quotient maps. No analytic
family or completed-to-convergent comparison is asserted. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
universe u
variable (K : Type u) [Field K] [CharZero K]

abbrev FormalRing := Formal K ⧸ formalJacobianIdeal K

theorem formalTjurinaRead_ker : RingHom.ker (formalTjurinaRead K) = formalJacobianIdeal K := by
  apply le_antisymm
  · intro f hf
    have h : mk K (box K f) = 0 := RingHom.mem_ker.mp hf
    have hp : box K f ∈ jacobianIdeal K := (Ideal.Quotient.eq_zero_iff_mem (I := jacobianIdeal K)).mp h
    have hb := formalJacobianIdeal_image_mem K hp
    have ht := formalTjurina_box_tail_mem K f
    simpa only [sub_add_cancel] using (formalJacobianIdeal K).add_mem ht hb
  · change (jacobianIdeal K).map (polynomialInclusion K) ≤ RingHom.ker (formalTjurinaRead K)
    apply Ideal.map_le_iff_le_comap.mpr
    intro p hp
    change polynomialInclusion K p ∈ RingHom.ker (formalTjurinaRead K)
    rw [RingHom.mem_ker, formalTjurinaRead_on_polynomial]
    exact (Ideal.Quotient.eq_zero_iff_mem (I := jacobianIdeal K)).mpr hp

def formalTjurinaEquiv : FormalRing K ≃+* Ring K :=
  (Ideal.quotEquivOfEq (formalTjurinaRead_ker K).symm).trans
    ((formalTjurinaRead K).quotientKerEquivOfSurjective (formalTjurinaRead_surjective K))

theorem formalTjurinaEquiv_mk (f : Formal K) :
    formalTjurinaEquiv K (Ideal.Quotient.mk (formalJacobianIdeal K) f) =
      formalTjurinaRead K f := by
  simp only [formalTjurinaEquiv, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]

theorem formalTjurinaEquiv_on_polynomial (p : Raw K) :
    formalTjurinaEquiv K (Ideal.Quotient.mk (formalJacobianIdeal K) (polynomialInclusion K p)) =
      mk K p := by
  rw [formalTjurinaEquiv_mk, formalTjurinaRead_on_polynomial]

def formalTjurinaAlgEquiv : FormalRing K ≃ₐ[K] Ring K where
  __ := formalTjurinaEquiv K
  commutes' r := by
    change formalTjurinaEquiv K
      (Ideal.Quotient.mk (formalJacobianIdeal K) (polynomialInclusion K (MvPolynomial.C r))) =
      mk K (MvPolynomial.C r)
    exact formalTjurinaEquiv_on_polynomial K (MvPolynomial.C r)

#print axioms formalTjurinaRead_ker
#print axioms formalTjurinaEquiv_mk
#print axioms formalTjurinaEquiv_on_polynomial
#print axioms formalTjurinaAlgEquiv
end HigherReconstruction.D5Contact.Formal.Geometry.Weyl.CentralTjurina
