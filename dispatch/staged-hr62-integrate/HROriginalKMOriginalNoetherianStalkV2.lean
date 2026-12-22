import HROriginalKMOriginalDiskNoetherian
import HigherReconstruction.D5GeoStalk
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.Ideal

/-! The Noetherian ring at the *actual* closed point of the
original affine target, with the original quotient and the
published localization. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalNoetherianStalk

open GenericDoubleRoot Weyl Singular HROriginalKMOriginalDiskNoetherian
universe u
variable {K : Type u} [Field K]

theorem actualD5AffineSurface_noetherian (c : K) : IsNoetherianRing (Surface c) := by
  letI : IsNoetherianRing (Base K) := actualD5OriginalDisk_noetherian K
  letI : IsNoetherianRing (Poly K) := inferInstanceAs (IsNoetherianRing (MvPolynomial Coord (Base K)))
  exact isNoetherianRing_of_surjective (Poly K) (Surface c) (Ideal.Quotient.mk (equation c))
    Ideal.Quotient.mk_surjective

theorem actualD5ClosedStalk_noetherian [CharZero K] (c : K) : IsNoetherianRing (Stalk c) := by
  have h := actualD5AffineSurface_noetherian c
  rw [isNoetherianRing_iff, isNoetherian_iff] at h ⊢
  exact OrderEmbedding.wellFounded (IsLocalization.orderEmbedding (denominators c) (Stalk c)).dual h

#print axioms actualD5AffineSurface_noetherian
#print axioms actualD5ClosedStalk_noetherian
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMOriginalNoetherianStalk
