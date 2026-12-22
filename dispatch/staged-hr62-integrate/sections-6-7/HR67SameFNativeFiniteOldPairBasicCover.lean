import HigherReconstruction.HR67SameFNativeFiniteGammaAffineCover
import D5ActualAtlasChartPrincipalBasis

/-! Basic opens of the actual old left chart cover its intersection
with the actual old right chart in X. This is only the base coverage
equality, not a coverage statement about the reduced closed fibre. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory TopologicalSpace
universe u
variable (X : Scheme.{u}) [CompactSpace X] (a b : Fin (nativeSameFFiniteAffineSize X))

abbrev nativeSameFFiniteOldPairOverlapOpen : X.Opens :=
  nativeSameFFiniteAffineOpen X a ⊓ nativeSameFFiniteAffineOpen X b

abbrev nativeSameFFiniteOldPairBasicIndex : Type u :=
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  nativeActualChartBasicBelow j (nativeSameFFiniteOldPairOverlapOpen X a b)

abbrev nativeSameFFiniteOldPairBasicOpen (t : nativeSameFFiniteOldPairBasicIndex X a b) : X.Opens :=
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  nativeActualChartBasicOpen j t.val

theorem nativeSameFFiniteOldPairBasicOpen_le_left (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    nativeSameFFiniteOldPairBasicOpen X a b t ≤ nativeSameFFiniteAffineOpen X a :=
  t.property.trans inf_le_left

theorem nativeSameFFiniteOldPairBasicOpen_le_right (t : nativeSameFFiniteOldPairBasicIndex X a b) :
    nativeSameFFiniteOldPairBasicOpen X a b t ≤ nativeSameFFiniteAffineOpen X b :=
  t.property.trans inf_le_right

theorem nativeSameFFiniteOldPairBasicOpen_cover :
    (⨆ t : nativeSameFFiniteOldPairBasicIndex X a b, nativeSameFFiniteOldPairBasicOpen X a b t) =
      nativeSameFFiniteOldPairOverlapOpen X a b := by
  let j := nativeSameFFiniteAffineOldIncl X a
  letI : IsOpenImmersion j := nativeSameFFiniteAffineOldIncl_open X a
  let O := nativeSameFFiniteOldPairOverlapOpen X a b
  change (⨆ t : nativeActualChartBasicBelow j O, nativeActualChartBasicOpen j t.val) = O
  refine le_antisymm (iSup_le fun t => t.property) ?_
  exact nativeActualChart_coverByBasicBelow j O (show O ≤ j.opensRange from inf_le_left)

#print axioms nativeSameFFiniteOldPairBasicOpen_le_left
#print axioms nativeSameFFiniteOldPairBasicOpen_le_right
#print axioms nativeSameFFiniteOldPairBasicOpen_cover
end HigherReconstruction.D5ActualAffine
end
