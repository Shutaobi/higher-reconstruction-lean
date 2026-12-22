import D5GeoKMUniversalFirstActualULocalizedWireKernel
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The first original u-wire graph over its literal principal open D(P_u)

The theorem is the actual gluing datum's four Spec arrows. In particular the
lower arrow is the original coordinate readback and the upper arrow is the
same localized ring map whose kernel was calculated on the actual D(A)
graph. It is not a transported arrow to a separately chosen ambient scheme.
-/

open AlgebraicGeometry CategoryTheory

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

universe u

noncomputable section

variable (K : Type u) [Field K]

def toOriginalAmbient : Spec (.of (OldUChart K)) ⟶ Spec (.of (FirstUProduct K)) :=
  Spec.map (CommRingCat.ofHom (firstURawToChart K))

def ambientPrincipalOpen :
    Spec (.of (firstUProductOriginalPu K)) ⟶ Spec (.of (FirstUProduct K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)))

def graphPrincipalOpen : Spec (.of (OldUPrincipal K)) ⟶ Spec (.of (OldUChart K)) :=
  Spec.map (CommRingCat.ofHom (oldUPrincipalRead K))

def toOriginalPrincipalAmbient :
    Spec (.of (OldUPrincipal K)) ⟶ Spec (.of (firstUProductOriginalPu K)) :=
  Spec.map (CommRingCat.ofHom (firstUProductPuToSixth K))

theorem ambientPrincipalOpen_open : IsOpenImmersion (ambientPrincipalOpen K) :=
  IsOpenImmersion.of_isLocalization (S := firstUProductOriginalPu K) (MvPolynomial.C (oldUPu K))

theorem graphPrincipalOpen_open : IsOpenImmersion (graphPrincipalOpen K) :=
  IsOpenImmersion.of_isLocalization (S := OldUPrincipal K) (oldUCoeff K (oldUPu K))

theorem ambientPrincipalOpen_range :
    Set.range (ambientPrincipalOpen K).base =
      (↑(PrimeSpectrum.basicOpen (MvPolynomial.C (oldUPu K) : FirstUProduct K)) :
        Set (PrimeSpectrum (FirstUProduct K))) :=
  PrimeSpectrum.localization_away_comap_range (firstUProductOriginalPu K) (MvPolynomial.C (oldUPu K))

theorem graphPrincipalOpen_range :
    Set.range (graphPrincipalOpen K).base =
      (↑(PrimeSpectrum.basicOpen (oldUCoeff K (oldUPu K))) : Set (PrimeSpectrum (OldUChart K))) :=
  PrimeSpectrum.localization_away_comap_range (OldUPrincipal K) (oldUCoeff K (oldUPu K))

private theorem principal_read_commutes :
    (firstUProductPuToSixth K).comp (algebraMap (FirstUProduct K) (firstUProductOriginalPu K)) =
      (oldUPrincipalRead K).comp (firstURawToChart K) := by
  apply RingHom.ext
  intro a
  change firstUProductPuToSixth K (algebraMap (FirstUProduct K) (firstUProductOriginalPu K) a) =
    oldUPrincipalRead K (firstURawToChart K a)
  unfold firstUProductPuToSixth
  apply IsLocalization.Away.lift_eq

theorem principalSpec_square :
    toOriginalPrincipalAmbient K ≫ ambientPrincipalOpen K =
      graphPrincipalOpen K ≫ toOriginalAmbient K := by
  unfold toOriginalPrincipalAmbient ambientPrincipalOpen graphPrincipalOpen toOriginalAmbient
  simp only [← Spec.map_comp, ← CommRingCat.ofHom_comp, principal_read_commutes]

theorem graphPrincipalOpen_is_ambient_preimage :
    Set.range (graphPrincipalOpen K).base =
      (toOriginalAmbient K).base ⁻¹' Set.range (ambientPrincipalOpen K).base := by
  rw [graphPrincipalOpen_range, ambientPrincipalOpen_range]
  ext x
  change oldUCoeff K (oldUPu K) ∉ x.asIdeal ↔
    (MvPolynomial.C (oldUPu K) : FirstUProduct K) ∉ x.asIdeal.comap (firstURawToChart K)
  rw [Ideal.mem_comap, firstURawToChart_C]

end

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPuOpen

#print axioms ambientPrincipalOpen_open
#print axioms graphPrincipalOpen_open
#print axioms ambientPrincipalOpen_range
#print axioms graphPrincipalOpen_range
#print axioms principalSpec_square
#print axioms graphPrincipalOpen_is_ambient_preimage
