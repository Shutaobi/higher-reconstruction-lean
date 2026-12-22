import HigherReconstruction.HR67SameFOriginalReducedClosedFibreGlueData
import HROriginalKMNativeGlueDescend

/-! Descend the actual chart reductions to the original ordinary F.
The two resulting projections still land in X and the very same
Spec(residue ring). Neither the ordinary fibre nor its cover is replaced. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeGlueDescend
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R)

private def nativeSameFOriginalReducedClosedFibreGluedVertexToOrdinary
    (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFOriginalReducedClosedFibrePairVertex f a ⟶ nativeSameFOriginalClosedFibre f :=
  nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a ≫
    nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a

private theorem nativeSameFOriginalReducedClosedFibreGluedToOrdinary_compatible
    (a b : (nativeSameFOriginalReducedClosedFibreGlueData f).J) :
    (nativeSameFOriginalReducedClosedFibreGlueData f).f a b ≫
        nativeSameFOriginalReducedClosedFibreGluedVertexToOrdinary f a.down =
      ((nativeSameFOriginalReducedClosedFibreGlueData f).t a b ≫
        (nativeSameFOriginalReducedClosedFibreGlueData f).f b a) ≫
          nativeSameFOriginalReducedClosedFibreGluedVertexToOrdinary f b.down := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a.down b.down
  let r := nativeSameFOriginalLeftReducedClosedFibrePair_right f a.down b.down
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a.down b.down
  let r₀ := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a.down
  let r₁ := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f b.down
  let u₀ := nativeBaseChangeChartIncl D a.down
  let u₁ := nativeBaseChangeChartIncl D b.down
  let p₀ := newPairLeft D a.down b.down
  let p₁ := newPairRight D a.down b.down
  let s := nativeSameFOriginalLeftReducedClosedFibrePair_swap f a.down b.down
  let l' := nativeSameFOriginalLeftReducedClosedFibrePair_left f b.down a.down
  have hl : l ≫ r₀ = q ≫ p₀ :=
    (nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a.down b.down).w
  have hr : r ≫ r₁ = q ≫ p₁ :=
    nativeSameFOriginalLeftReducedClosedFibrePair_right_toOrdinary f a.down b.down
  have hs : s ≫ l' = r := nativeSameFOriginalLeftReducedClosedFibrePair_swap_left f a.down b.down
  have hu : p₀ ≫ u₀ = p₁ ≫ u₁ := (newPair_in_baseChanged D a.down b.down).w
  change l ≫ (r₀ ≫ u₀) = (s ≫ l') ≫ (r₁ ≫ u₁)
  calc
    _ = (q ≫ p₀) ≫ u₀ := by rw [← Category.assoc, hl]
    _ = q ≫ (p₀ ≫ u₀) := Category.assoc _ _ _
    _ = q ≫ (p₁ ≫ u₁) := congrArg (fun g => q ≫ g) hu
    _ = r ≫ (r₁ ≫ u₁) := by
      symm
      rw [← Category.assoc, hr, Category.assoc]
    _ = _ := by rw [hs]

def nativeSameFOriginalReducedClosedFibreGluedToOrdinary :
    nativeSameFOriginalReducedClosedFibreGlued f ⟶ nativeSameFOriginalClosedFibre f :=
  nativeGlueDescend (nativeSameFOriginalReducedClosedFibreGlueData f)
    (fun a => nativeSameFOriginalReducedClosedFibreGluedVertexToOrdinary f a.down)
    (nativeSameFOriginalReducedClosedFibreGluedToOrdinary_compatible f)

theorem nativeSameFOriginalReducedClosedFibreGluedToOrdinary_reads (a : Fin (nativeSameFFiniteAffineSize X)) :
    nativeSameFOriginalReducedClosedFibreGluedChartIncl f a ≫
        nativeSameFOriginalReducedClosedFibreGluedToOrdinary f =
      nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a ≫
        nativeBaseChangeChartIncl (nativeSameFOriginalClosedFibreAtlasData f) a :=
  nativeGlueDescend_reads (nativeSameFOriginalReducedClosedFibreGlueData f)
    (fun a => nativeSameFOriginalReducedClosedFibreGluedVertexToOrdinary f a.down)
    (nativeSameFOriginalReducedClosedFibreGluedToOrdinary_compatible f) ⟨a⟩

abbrev nativeSameFOriginalReducedClosedFibreGluedToX :
    nativeSameFOriginalReducedClosedFibreGlued f ⟶ X :=
  nativeSameFOriginalReducedClosedFibreGluedToOrdinary f ≫ nativeSameFOriginalClosedFibre_toX f

abbrev nativeSameFOriginalReducedClosedFibreGluedToResidue :
    nativeSameFOriginalReducedClosedFibreGlued f ⟶ Spec (CommRingCat.of (NativeSameFClosedResidueRing R)) :=
  nativeSameFOriginalReducedClosedFibreGluedToOrdinary f ≫ nativeSameFOriginalClosedFibre_toResidue f

theorem nativeSameFOriginalReducedClosedFibreGlued_base_square :
    nativeSameFOriginalReducedClosedFibreGluedToX f ≫ f =
      nativeSameFOriginalReducedClosedFibreGluedToResidue f ≫ nativeSameFOriginalClosedPoint R := by
  let i := nativeSameFOriginalReducedClosedFibreGluedToOrdinary f
  let x := nativeSameFOriginalClosedFibre_toX f
  let k := nativeSameFOriginalClosedFibre_toResidue f
  let s := nativeSameFOriginalClosedPoint R
  have h : x ≫ f = k ≫ s := (nativeSameFOriginalClosedFibre_isPullback f).w
  calc
    (i ≫ x) ≫ f = i ≫ (x ≫ f) := Category.assoc _ _ _
    _ = i ≫ (k ≫ s) := congrArg (fun g => i ≫ g) h
    _ = (i ≫ k) ≫ s := (Category.assoc _ _ _).symm

#print axioms nativeSameFOriginalReducedClosedFibreGluedToOrdinary_reads
#print axioms nativeSameFOriginalReducedClosedFibreGlued_base_square
end HigherReconstruction.D5ActualAffine
end
