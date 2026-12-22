import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Descend a quotient through a surjective map whose kernel it contains.
The equivalence reads the same representatives and is not a radical
quotient. This will compare the original closed affine fibre rings. -/
noncomputable section
namespace HigherReconstruction.HROriginalKMQuotientAlongSurjection
universe u v
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S]
variable (f : R →+* S) (hf : Function.Surjective f) (I : Ideal R)
variable (h : RingHom.ker f ≤ I)

include hf h in
private theorem quotientAlongSurjection_ker :
    RingHom.ker ((Ideal.Quotient.mk (Ideal.map f I)).comp f) = I := by
  rw [RingHom.ker_eq_comap_bot, ← Ideal.comap_comap, ← RingHom.ker, Ideal.mk_ker,
    Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr h]

private theorem quotientAlongSurjection_surj (p : R →+* S) (hp : Function.Surjective p) (J : Ideal R) :
    Function.Surjective ((Ideal.Quotient.mk (Ideal.map p J)).comp p) :=
  Ideal.Quotient.mk_surjective.comp hp

def quotientAlongSurjection :
    R ⧸ I ≃+* S ⧸ Ideal.map f I :=
  (Ideal.quotEquivOfEq (quotientAlongSurjection_ker f hf I h).symm).trans
    (RingHom.quotientKerEquivOfSurjective (quotientAlongSurjection_surj f hf I))

theorem quotientAlongSurjection_mk (x : R) :
    quotientAlongSurjection f hf I h (Ideal.Quotient.mk I x) =
      Ideal.Quotient.mk (Ideal.map f I) (f x) := by
  change RingHom.quotientKerEquivOfSurjective
    (quotientAlongSurjection_surj f hf I) (Ideal.Quotient.mk _ x) = _
  exact RingHom.quotientKerEquivOfSurjective_apply_mk _ x

#print axioms quotientAlongSurjection
#print axioms quotientAlongSurjection_mk
end HigherReconstruction.HROriginalKMQuotientAlongSurjection
