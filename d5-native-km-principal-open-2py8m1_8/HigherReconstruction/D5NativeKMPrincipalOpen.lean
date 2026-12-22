import HigherReconstruction.D5NativeKMSpec
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! These are only the principal open arrows on the exact first KM chart spectra. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
open AlgebraicGeometry CategoryTheory
universe u
variable {K : Type u} [Field K]

instance principalOpenArrow (c : K) (d : Side (Local.BaseRing c)) :
    IsOpenImmersion (overlapToChart c d) :=
  Scheme.basic_open_isOpenImmersion (R := chartRing c d) (coord d)

theorem exact_principal_range (c : K) (d : Side (Local.BaseRing c)) :
    (overlapToChart c d).opensRange = PrimeSpectrum.basicOpen (coord d) := by
  apply TopologicalSpace.Opens.ext
  change Set.range (PrimeSpectrum.comap (algebraMap (Chart d) (Overlap d))) =
    (PrimeSpectrum.basicOpen (coord d) : Set (PrimeSpectrum (Chart d)))
  exact PrimeSpectrum.localization_away_comap_range (Overlap d) (coord d)

theorem actual_overlap_principal_pair (c : K) (i : {k : K // k^2 = -1}) :
    ((overlapToChart c (actual c i)).opensRange = PrimeSpectrum.basicOpen (coord (actual c i))) ∧
    ((overlapToChart c (actual c i).rev).opensRange =
      PrimeSpectrum.basicOpen (coord (actual c i).rev)) :=
  ⟨exact_principal_range c (actual c i), exact_principal_range c (actual c i).rev⟩

#print axioms principalOpenArrow
#print axioms actual_overlap_principal_pair

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.Spectra
end
