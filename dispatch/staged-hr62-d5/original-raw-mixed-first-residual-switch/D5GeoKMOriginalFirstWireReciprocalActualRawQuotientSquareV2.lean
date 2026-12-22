import D5GeoKMOriginalFirstWireReciprocalActualRawQuotient
import D5GeoKMOriginalFirstWireReciprocalQuotientRawReads

/-! The independently defined original raw reciprocal graph switch and
the smaller first-wire graph switch are the same switch under the
proved U/V cut identifications. It commutes in both directions. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalGraphQuotient_ext {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) {F G : R ⧸ I →+* S}
    (h : ∀ a, F (Ideal.Quotient.mk I a) = G (Ideal.Quotient.mk I a)) : F = G := by
  apply RingHom.ext
  intro b
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact h a

private theorem actualReciprocalSquare_reverse {A B C D : Type u} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    (e : A ≃+* B) (q : C ≃+* D) (p : A ≃+* C) (r : B ≃+* D)
    (h : r.toRingHom.comp e.toRingHom = q.toRingHom.comp p.toRingHom) :
    p.toRingHom.comp e.symm.toRingHom = q.symm.toRingHom.comp r.toRingHom := by
  apply RingHom.ext
  intro b
  apply q.injective
  have hb : r (e (e.symm b)) = q (p (e.symm b)) := DFunLike.congr_fun h (e.symm b)
  exact (hb.symm.trans (congrArg r (e.apply_symm_apply b))).trans (q.apply_symm_apply (r b)).symm

variable (K : Type u) [Field K] [CharZero K]

theorem originalFirstWireReciprocal_actual_raw_quotient_square (f : Fin 4 → Bool) :
    (originalFirstWireVActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).toRingHom.comp (originalFirstWireUActualRawCutEquiv K f).toRingHom := by
  apply reciprocalGraphQuotient_ext (RingHom.ker (originalRawReciprocalUFrameDense K f))
  intro a
  have hr := originalRawReciprocalFourFrame_cutEquiv_read K f a
  have hV := originalFirstWireVActualRawCutEquiv_mk K f (firstRawReciprocalFourEquiv K a)
  have hU := originalFirstWireUActualRawCutEquiv_mk K f a
  have hs := originalFirstWireReciprocalGraphEquiv_raw K f a
  exact ((congrArg (originalFirstWireVActualRawCutEquiv K f) hr).trans hV).trans
    (((congrArg (originalFirstWireReciprocalGraphEquiv K f) hU).trans hs).symm)

theorem originalFirstWireReciprocal_actual_raw_quotient_square_symm (f : Fin 4 → Bool) :
    (originalFirstWireUActualRawCutEquiv K f).toRingHom.comp (originalRawReciprocalFourFrame_cutEquiv K f).symm.toRingHom =
      (originalFirstWireReciprocalGraphEquiv K f).symm.toRingHom.comp (originalFirstWireVActualRawCutEquiv K f).toRingHom :=
  actualReciprocalSquare_reverse (originalRawReciprocalFourFrame_cutEquiv K f) (originalFirstWireReciprocalGraphEquiv K f)
    (originalFirstWireUActualRawCutEquiv K f) (originalFirstWireVActualRawCutEquiv K f)
    (originalFirstWireReciprocal_actual_raw_quotient_square K f)

#print axioms originalFirstWireReciprocal_actual_raw_quotient_square
#print axioms originalFirstWireReciprocal_actual_raw_quotient_square_symm

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
