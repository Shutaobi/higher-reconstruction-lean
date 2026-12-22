import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePair
import HROriginalKMNativeBaseChangeAtlasSwap

/-! The diagonal left-reduced pair is its own reduced vertex chart.
The inverse is the pullback lift of the actual ordinary diagonal
section after the same chart reduction. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a : Fin (nativeSameFFiniteAffineSize X))

private theorem nativeSameFOriginalLeftReducedClosedFibrePair_diagonal_square :
    (𝟙 (nativeSameFOriginalReducedClosedFibrePairVertex f a)) ≫
      nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a =
    (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a ≫
      newPairSelfSection (nativeSameFOriginalClosedFibreAtlasData f) a) ≫
        newPairLeft (nativeSameFOriginalClosedFibreAtlasData f) a a := by
  rw [Category.id_comp, Category.assoc, newPairSelfSection_left (nativeSameFOriginalClosedFibreAtlasData f) a,
    Category.comp_id]

def nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection :
    nativeSameFOriginalReducedClosedFibrePairVertex f a ⟶
      nativeSameFOriginalLeftReducedClosedFibrePair f a a :=
  pullback.lift (𝟙 _)
    (nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a ≫
      newPairSelfSection (nativeSameFOriginalClosedFibreAtlasData f) a)
    (nativeSameFOriginalLeftReducedClosedFibrePair_diagonal_square f a)

theorem nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_left :
    nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection f a ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_left f a a = 𝟙 _ :=
  pullback.lift_fst _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_toOrdinary :
    nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection f a ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a a =
    nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a ≫
      newPairSelfSection (nativeSameFOriginalClosedFibreAtlasData f) a :=
  pullback.lift_snd _ _ _

theorem nativeSameFOriginalLeftReducedClosedFibrePair_left_diagonal_inv :
    nativeSameFOriginalLeftReducedClosedFibrePair_left f a a ≫
      nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection f a = 𝟙 _ := by
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a a
  let d := nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection f a
  letI : IsOpenImmersion l := nativeSameFOriginalLeftReducedClosedFibrePair_left_open f a a
  have h : d ≫ l = 𝟙 _ := nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_left f a
  change l ≫ d = 𝟙 _
  apply (cancel_mono l).mp
  calc
    (l ≫ d) ≫ l = l ≫ (d ≫ l) := Category.assoc _ _ _
    _ = l := by rw [h, Category.comp_id]
    _ = (𝟙 _) ≫ l := (Category.id_comp l).symm

theorem nativeSameFOriginalLeftReducedClosedFibrePair_left_diagonal_iso :
    IsIso (nativeSameFOriginalLeftReducedClosedFibrePair_left f a a) :=
  ⟨⟨nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection f a,
    nativeSameFOriginalLeftReducedClosedFibrePair_left_diagonal_inv f a,
    nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_left f a⟩⟩

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_left
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_diagonalSection_toOrdinary
#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_left_diagonal_iso
end HigherReconstruction.D5ActualAffine
end
