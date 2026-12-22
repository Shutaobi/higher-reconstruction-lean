import HigherReconstruction.HR67SameFNativeFiniteOldPairBasicCover
import HROriginalKMNativeBaseChangeAtlasPair

/-! The normalized original chart has the same range, and the existing
open-immersion pullback range theorem identifies the image of the
actual oldPair of the native atlas with the intersection covered by
the literal old basic windows. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable (X : Scheme.{u}) [CompactSpace X] (a b : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFFiniteGammaAffineCover_range :
    Set.range ((nativeSameFFiniteGammaAffineCover X).f a).base =
      (nativeSameFFiniteAffineOpen X a : Set X) := by
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let E := nativeSameFFiniteGammaAffineChartIso X a
  change Set.range (nativeSameFFiniteGammaAffineIncl X a).base = (j.opensRange : Set X)
  rw [nativeSameFFiniteGammaAffineIncl_reads X a]
  exact congrArg (fun V : X.Opens => (V : Set X)) (Scheme.Hom.opensRange_comp_of_isIso E.hom j)

theorem nativeSameFFiniteGammaAffineOldPair_toOld_range :
    let C := nativeSameFFiniteGammaAffineCover X
    Set.range (oldPairLeft (C := C) a b ≫ C.f a).base =
      (nativeSameFFiniteOldPairOverlapOpen X a b : Set X) := by
  let C := nativeSameFFiniteGammaAffineCover X
  calc
    Set.range (oldPairLeft (C := C) a b ≫ C.f a).base =
        Set.range (C.f a).base ∩ Set.range (C.f b).base :=
      IsOpenImmersion.range_pullback_to_base_of_left (C.f a) (C.f b)
    _ = _ := by
      change Set.range ((nativeSameFFiniteGammaAffineCover X).f a).base ∩
          Set.range ((nativeSameFFiniteGammaAffineCover X).f b).base =
        (nativeSameFFiniteAffineOpen X a : Set X) ∩ (nativeSameFFiniteAffineOpen X b : Set X)
      rw [nativeSameFFiniteGammaAffineCover_range X a, nativeSameFFiniteGammaAffineCover_range X b]

theorem nativeSameFFiniteOldPairBasicOpen_cover_range :
    let C := nativeSameFFiniteGammaAffineCover X
    ((⨆ t : nativeSameFFiniteOldPairBasicIndex X a b, nativeSameFFiniteOldPairBasicOpen X a b t : X.Opens) : Set X) =
      Set.range (oldPairLeft (C := C) a b ≫ C.f a).base :=
  (congrArg (fun V : X.Opens => (V : Set X)) (nativeSameFFiniteOldPairBasicOpen_cover X a b)).trans
    (nativeSameFFiniteGammaAffineOldPair_toOld_range X a b).symm

#print axioms nativeSameFFiniteGammaAffineCover_range
#print axioms nativeSameFFiniteGammaAffineOldPair_toOld_range
#print axioms nativeSameFFiniteOldPairBasicOpen_cover_range
end HigherReconstruction.D5ActualAffine
end
