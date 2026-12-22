import D5GeoKMLocalizedActualGraphCut

/-! A surjective presentation of the actual ambient before reading the
graph induces the canonical equivalence of its two affine kernel cuts.
No denominator is inverted, and the old quotient remains the same. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut

universe u v w
variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] {S : Type w} [CommRing S]

private theorem normalizedCut_comp_ker (m : A →+* B) (g : B →+* S) :
    RingHom.ker (g.comp m) = RingHom.ker ((cutRead g).comp m) := by
  have h : g.kerLift.comp ((cutRead g).comp m) = g.comp m := by
    apply RingHom.ext
    intro a
    exact RingHom.kerLift_mk g (m a)
  exact h ▸ (RingHom.ker_comp_of_injective ((cutRead g).comp m) (RingHom.kerLift_injective g))

def normalizedCutOfSurj (m : A →+* B) (g : B →+* S) (hm : Function.Surjective m) :
    Cut (g.comp m) ≃+* Cut g :=
  (Ideal.quotEquivOfEq (normalizedCut_comp_ker m g)).trans
    (((cutRead g).comp m).quotientKerEquivOfSurjective
      ((show Function.Surjective (cutRead g) from Ideal.Quotient.mk_surjective).comp hm))

theorem normalizedCutOfSurj_mk (m : A →+* B) (g : B →+* S) (hm : Function.Surjective m) (a : A) :
    normalizedCutOfSurj m g hm (cutRead (g.comp m) a) = cutRead g (m a) := by
  change normalizedCutOfSurj m g hm (Ideal.Quotient.mk (RingHom.ker (g.comp m)) a) = cutRead g (m a)
  rw [normalizedCutOfSurj, RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk, RingHom.comp_apply]

def normalizedCutOfSurj_readEq (m : A →+* B) (g : B →+* S) (F : A →+* S)
    (hm : Function.Surjective m) (hF : g.comp m = F) : Cut F ≃+* Cut g :=
  (Ideal.quotEquivOfEq (congrArg RingHom.ker hF.symm)).trans (normalizedCutOfSurj m g hm)

theorem normalizedCutOfSurj_readEq_mk (m : A →+* B) (g : B →+* S) (F : A →+* S)
    (hm : Function.Surjective m) (hF : g.comp m = F) (a : A) :
    normalizedCutOfSurj_readEq m g F hm hF (cutRead F a) = cutRead g (m a) := by
  rw [normalizedCutOfSurj_readEq, RingEquiv.trans_apply]
  have h : Ideal.quotEquivOfEq (congrArg RingHom.ker hF.symm) (cutRead F a) = cutRead (g.comp m) a :=
    Ideal.quotEquivOfEq_mk _ _
  rw [h, normalizedCutOfSurj_mk]

#print axioms normalizedCutOfSurj_mk
#print axioms normalizedCutOfSurj_readEq_mk

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.ActualGraphCut
