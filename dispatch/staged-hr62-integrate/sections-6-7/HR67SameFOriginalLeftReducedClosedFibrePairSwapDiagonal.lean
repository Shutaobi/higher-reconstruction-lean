import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairSwap

/-! The same reduced swap is the identity on the diagonal pair. This
follows on the original ordinary projection, which is a scheme mono. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibrePair_swap_diagonal :
    nativeSameFOriginalLeftReducedClosedFibrePair_swap f a a = 𝟙 _ := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a a
  letI : Mono q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono f a a
  apply (cancel_mono q).mp
  calc
    _ = q ≫ newPairSwap D a a :=
      nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary f a a
    _ = q := by rw [newPairSwap_diagonal D a, Category.comp_id]
    _ = (𝟙 _) ≫ q := (Category.id_comp q).symm

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_swap_diagonal
end HigherReconstruction.D5ActualAffine
end
