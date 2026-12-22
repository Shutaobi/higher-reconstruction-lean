import HROriginalKMPublishedCompletedBirationalOpen

/-! The actual independent completed source is irreducible if its
actual affine target ring is a domain. This needs the already proved
dense inverse image of the literal off-section open; it is not a
claim of normality of the completed target or of source reducedness. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBirationalIrreducible
universe u

theorem irreducibleSpace_of_dense_open_iso {X Y : Scheme.{u}} [IrreducibleSpace Y]
    (p : X ⟶ Y) (U : Y.Opens) (hY : Dense U.1) (hX : Dense (p ⁻¹ᵁ U).1)
    (hp : IsIso (p ∣_ U)) : IrreducibleSpace X := by
  letI : IsIso (p ∣_ U) := hp
  let V := p ⁻¹ᵁ U
  have hU : IsIrreducible U.1 := by
    apply isIrreducible_iff_closure.mp
    rw [hY.closure_eq]
    exact IrreducibleSpace.isIrreducible_univ Y
  letI : IrreducibleSpace U.toScheme := Subtype.irreducibleSpace hU
  let j : U.toScheme ⟶ X := inv (p ∣_ U) ≫ V.ι
  have hr : Set.range j.base = V.1 := by
    have hs : Function.Surjective (inv (p ∣_ U)).base :=
      (inv (p ∣_ U)).homeomorph.surjective
    change Set.range (V.ι.base ∘ (inv (p ∣_ U)).base) = V.1
    rw [Set.range_comp, Set.range_eq_univ.mpr hs, Set.image_univ, Scheme.Opens.range_ι]
    rfl
  have hj : IsIrreducible (Set.range j.base) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ U.toScheme).image _ j.base.hom.continuous.continuousOn
  have hV := hr ▸ hj
  apply (irreducibleSpace_def X).mpr
  change IsIrreducible (Set.univ : Set X)
  rw [← hX.closure_eq]
  exact hV.closure

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMBirationalIrreducible

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
open GenericDoubleRoot Weyl Singular
open HROriginalPublishedIndependentCompleted HROriginalCompletedOffSectionIso
open HROriginalKMBirationalIrreducible
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

theorem publishedCompleted_irreducible (hR : IsDomain (Local.BaseRing c)) :
    IrreducibleSpace (publishedIndependentCompleted K c i hi) := by
  letI : IsDomain (Local.BaseRing c) := hR
  letI : IrreducibleSpace (Spec (CommRingCat.of (Local.BaseRing c))) :=
    inferInstanceAs (IrreducibleSpace (PrimeSpectrum (Local.BaseRing c)))
  obtain ⟨hY, hX, hp⟩ := originalPublishedCompleted_offSection_dense_iso K c i hi
  exact irreducibleSpace_of_dense_open_iso
    (publishedIndependentCompletedContraction K c i hi) (originalCompletedOffSectionOpen c) hY hX hp

#print axioms irreducibleSpace_of_dense_open_iso
#print axioms publishedCompleted_irreducible
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedOffDensity
