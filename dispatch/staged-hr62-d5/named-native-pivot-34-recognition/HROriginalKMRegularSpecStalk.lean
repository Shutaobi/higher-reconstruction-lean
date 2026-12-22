import HROriginalKMRegularLocalTransport
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Read a regular ring on its genuine affine scheme stalks and
transport along actual open immersion stalk maps. The local ring is
not an extra input: Spec stalks use the standard isomorphism with
the corresponding prime localization. -/
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace HigherReconstruction.D5Contact.HROriginalRegularitySemantics
universe u

def SchemeRegularStalkAt (X : Scheme.{u}) (x : X) : Prop :=
  letI := X.isLocalRing x
  RegularLocalRingByDimension (X.presheaf.stalk x)

theorem regularActualSpecStalk (R : CommRingCat.{u}) (p : Spec R)
    (h : RegularRing R) : SchemeRegularStalkAt (Spec R) p := by
  letI := (Spec R).isLocalRing p
  let q : PrimeSpectrum R := p
  let I : Ideal R := q.asIdeal
  letI : I.IsPrime := q.isPrime
  have hp : RegularLocalAt I := h.2 I ‹I.IsPrime›
  let e : ((Spec R).presheaf.stalk p) ≃+* Localization.AtPrime I :=
    (StructureSheaf.stalkIso R q).commRingCatIsoToRingEquiv
  exact regularLocalRingByDimension_across e.symm (regularLocalRingByDimension_atPrime I hp)

theorem regularActualStalk_along_open {U X : Scheme.{u}} (f : U ⟶ X) [IsOpenImmersion f]
    (x : U) (h : SchemeRegularStalkAt U x) : SchemeRegularStalkAt X (f.base x) := by
  letI := U.isLocalRing x
  letI := X.isLocalRing (f.base x)
  let e := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact regularLocalRingByDimension_across e.symm h

#print axioms regularActualSpecStalk
#print axioms regularActualStalk_along_open
end HigherReconstruction.D5Contact.HROriginalRegularitySemantics
