import HigherReconstruction.HWLink
import HigherReconstruction.D5GeoJetDescent

/-!
# Passing the jet criterion to the localization of the actual quotient
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Height.Prime FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u
set_option maxRecDepth 4000
set_option maxHeartbeats 700000



namespace Along
variable {A B : Type u} [CommRing A] [CommRing B] (P : Ideal A) (Q : Ideal B)
  [P.IsPrime] [Q.IsPrime] (π : A →+* B) (up : P = Q.comap π)

variable (onto : Function.Surjective π) (I : Ideal (loc P))
  (hI : I = (RingHom.ker π).map (into P))

def quotientIso : (loc P ⧸ I) ≃+* loc Q :=
  (Ideal.quotEquivOfEq (hI.trans (link_ker P Q π up onto).symm)).trans
    (RingHom.quotientKerEquivOfSurjective (link_surj P Q π up onto))

theorem quotientIso_on (a : A) :
    quotientIso P Q π up onto I hI (Ideal.Quotient.mk I (into P a)) = into Q (π a) :=
  link_base P Q π up a

theorem quotientIso_ideal : (((P.map (into P)).map (Ideal.Quotient.mk I)).map
    (quotientIso P Q π up onto I hI).toRingHom) = Q.map (into Q) := by
  have e : ((quotientIso P Q π up onto I hI).toRingHom.comp (Ideal.Quotient.mk I)).comp (into P) =
      (into Q).comp π := RingHom.ext (quotientIso_on P Q π up onto I hI)
  rw [Ideal.map_map,Ideal.map_map,e,←Ideal.map_map,up,Ideal.map_comap_of_surjective _ onto]

#print axioms quotientIso_on
#print axioms quotientIso_ideal
end Along

namespace Transport
variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
  {I : Ideal A} {J : Ideal B} {T : Ideal C} {q : A →+* C}
  (e : A ≃+* B) (eqn : I.map e.toRingHom = J)

include eqn in
theorem recognize (h : Jets.Recognizes I T q) :
    Jets.Recognizes J T (q.comp e.symm.toRingHom) := by
  constructor
  · intro n x
    rw [RingHom.comp_apply,h.strict,←eqn,←Ideal.map_pow,
      Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    refine ⟨fun z => ⟨_,z,e.apply_symm_apply x⟩,?_⟩
    rintro ⟨a,ha,rfl⟩
    change e.symm (e a) ∈ _
    rwa [e.symm_apply_apply]
  · intro n x
    obtain ⟨a,ha⟩ := h.dense n x
    refine ⟨e a,?_⟩
    change x - q (e.symm (e a)) ∈ _
    rwa [e.symm_apply_apply]

#print axioms recognize
end Transport

end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

