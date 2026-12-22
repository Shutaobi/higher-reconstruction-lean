import D5GeoKMOriginalFirstWireReciprocalPolynomialEquiv
import D5GeoKMOriginalFirstWireReciprocalGraphIdeal

/-! Both directions of the reciprocal on the *same original frame f*
after cutting the two smaller first-wire products by their actual
graph ideals. No hypothesis about the global ambient graph closure
or about commutation of closure with base change enters. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth

universe u

private theorem reciprocalIdeal_symm_map {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (h : I.map e.toRingHom = J) :
    J.map e.symm.toRingHom = I := by
  have hc : e.symm.toRingHom.comp e.toRingHom = RingHom.id R :=
    RingHom.ext (fun a => e.symm_apply_apply a)
  rw [← h, Ideal.map_map, hc, Ideal.map_id]

private theorem reciprocalQuotient_symm_mk {R S : Type u} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (e : R ≃+* S) (h : I.map e.toRingHom = J) (b : S) :
    (Ideal.quotientEquiv I J e h.symm).symm (Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk I (e.symm b) := by
  apply (Ideal.quotientEquiv I J e h.symm).injective
  rw [RingEquiv.apply_symm_apply, Ideal.quotientEquiv_mk, RingEquiv.apply_symm_apply]

variable (K : Type u) [Field K] [CharZero K]

theorem originalFirstWireReciprocal_graph_ideal_forward (f : Fin 4 → Bool) :
    (originalFirstWireUReciprocalGraphIdeal K f).map (originalFirstWireReciprocalPolynomialEquiv K).toRingHom =
      originalFirstWireVReciprocalGraphIdeal K f := by
  rw [originalFirstWireReciprocalPolynomialEquiv_hom]
  exact originalFirstWireReciprocal_graph_ideal_map K f

theorem originalFirstWireReciprocal_graph_ideal_backward (f : Fin 4 → Bool) :
    (originalFirstWireVReciprocalGraphIdeal K f).map (originalFirstWireReciprocalPolynomialEquiv K).symm.toRingHom =
      originalFirstWireUReciprocalGraphIdeal K f :=
  reciprocalIdeal_symm_map (originalFirstWireUReciprocalGraphIdeal K f) (originalFirstWireVReciprocalGraphIdeal K f)
    (originalFirstWireReciprocalPolynomialEquiv K) (originalFirstWireReciprocal_graph_ideal_forward K f)

abbrev FirstWireUReciprocalGraphCut (f : Fin 4 → Bool) :=
  FirstWireUReciprocalProduct K ⧸ originalFirstWireUReciprocalGraphIdeal K f

abbrev FirstWireVReciprocalGraphCut (f : Fin 4 → Bool) :=
  FirstWireVReciprocalProduct K ⧸ originalFirstWireVReciprocalGraphIdeal K f

def originalFirstWireReciprocalGraphEquiv (f : Fin 4 → Bool) :
    FirstWireUReciprocalGraphCut K f ≃+* FirstWireVReciprocalGraphCut K f :=
  Ideal.quotientEquiv (originalFirstWireUReciprocalGraphIdeal K f) (originalFirstWireVReciprocalGraphIdeal K f)
    (originalFirstWireReciprocalPolynomialEquiv K) (originalFirstWireReciprocal_graph_ideal_forward K f).symm

theorem originalFirstWireReciprocalGraphEquiv_mk (f : Fin 4 → Bool) (a : FirstWireUReciprocalProduct K) :
    originalFirstWireReciprocalGraphEquiv K f (Ideal.Quotient.mk (originalFirstWireUReciprocalGraphIdeal K f) a) =
      Ideal.Quotient.mk (originalFirstWireVReciprocalGraphIdeal K f) (originalFirstWireReciprocalPolynomialEquiv K a) :=
  Ideal.quotientEquiv_mk _ _ _ _ a

theorem originalFirstWireReciprocalGraphEquiv_symm_mk (f : Fin 4 → Bool) (b : FirstWireVReciprocalProduct K) :
    (originalFirstWireReciprocalGraphEquiv K f).symm (Ideal.Quotient.mk (originalFirstWireVReciprocalGraphIdeal K f) b) =
      Ideal.Quotient.mk (originalFirstWireUReciprocalGraphIdeal K f) ((originalFirstWireReciprocalPolynomialEquiv K).symm b) :=
  reciprocalQuotient_symm_mk (originalFirstWireUReciprocalGraphIdeal K f) (originalFirstWireVReciprocalGraphIdeal K f)
    (originalFirstWireReciprocalPolynomialEquiv K) (originalFirstWireReciprocal_graph_ideal_forward K f) b

#print axioms originalFirstWireReciprocal_graph_ideal_forward
#print axioms originalFirstWireReciprocal_graph_ideal_backward
#print axioms originalFirstWireReciprocalGraphEquiv_mk
#print axioms originalFirstWireReciprocalGraphEquiv_symm_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
