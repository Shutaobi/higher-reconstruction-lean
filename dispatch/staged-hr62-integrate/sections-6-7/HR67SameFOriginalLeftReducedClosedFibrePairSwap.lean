import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairRight
import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePairOrdinaryMono
import HROriginalKMNativeBaseChangeAtlasSwap

/-! Symmetry of the two actual left-reduced pair constructions. The
ordinary pair swap and the descended right arrow lift to the reversed
pair. The original projection is monic, so the original involution
gives a reduced involution and the right arrow is an open immersion. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

private theorem nativeSameFOriginalLeftReducedClosedFibrePair_swap_condition :
    nativeSameFOriginalLeftReducedClosedFibrePair_right f a b ≫
      nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b =
    (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
      newPairSwap (nativeSameFOriginalClosedFibreAtlasData f) a b) ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) b a := by
  rw [Category.assoc, newPairSwap_left (nativeSameFOriginalClosedFibreAtlasData f) a b]
  exact nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary f a b

def nativeSameFOriginalLeftReducedClosedFibrePair_swap :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f b a :=
  pullback.lift (nativeSameFOriginalLeftReducedClosedFibrePair_right f a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
      newPairSwap (nativeSameFOriginalClosedFibreAtlasData f) a b)
    (nativeSameFOriginalLeftReducedClosedFibrePair_swap_condition f a b)

theorem nativeSameFOriginalLeftReducedClosedFibrePair_swap_left :
    nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_left f b a =
      nativeSameFOriginalLeftReducedClosedFibrePair_right f a b :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b ≫
        nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f b a =
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b ≫
        newPairSwap (nativeSameFOriginalClosedFibreAtlasData f) a b :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibrePair_swap_twice :
    nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_swap f b a = 𝟙 _ := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let q' := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f b a
  let s := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b
  let s' := nativeSameFOriginalLeftReducedClosedFibrePair_swap f b a
  let S := newPairSwap D a b
  let S' := newPairSwap D b a
  letI : Mono q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono f a b
  have h : s ≫ q' = q ≫ S := nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary f a b
  have h' : s' ≫ q = q' ≫ S' := nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary f b a
  have hS : S ≫ S' = 𝟙 _ := newPairSwap_twice D a b
  change s ≫ s' = 𝟙 _
  apply (cancel_mono q).mp
  calc
    (s ≫ s') ≫ q = s ≫ (q' ≫ S') := by rw [Category.assoc, h']
    _ = (q ≫ S) ≫ S' := by rw [← Category.assoc, h]
    _ = q := by rw [Category.assoc, hS, Category.comp_id]
    _ = (𝟙 _) ≫ q := (Category.id_comp q).symm

def nativeSameFOriginalLeftReducedClosedFibrePair_swapIso :
    nativeSameFOriginalLeftReducedClosedFibrePair f a b ≅
      nativeSameFOriginalLeftReducedClosedFibrePair f b a where
  hom := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a b
  inv := nativeSameFOriginalLeftReducedClosedFibrePair_swap f b a
  hom_inv_id := nativeSameFOriginalLeftReducedClosedFibrePair_swap_twice f a b
  inv_hom_id := nativeSameFOriginalLeftReducedClosedFibrePair_swap_twice f b a

theorem nativeSameFOriginalLeftReducedClosedFibrePair_right_open :
    IsOpenImmersion (nativeSameFOriginalLeftReducedClosedFibrePair_right f a b) := by
  let e := nativeSameFOriginalLeftReducedClosedFibrePair_swapIso f a b
  let p := nativeSameFOriginalLeftReducedClosedFibrePair_left f b a
  letI : IsOpenImmersion p := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f b a
  letI : IsIso e.hom := inferInstance
  have h : e.hom ≫ p = nativeSameFOriginalLeftReducedClosedFibrePair_right f a b :=
    nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a b
  rw [← h]
  infer_instance

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_swap_left
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_swap_toOrdinary
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_swap_twice
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_right_open
end HigherReconstruction.D5ActualAffine
end
