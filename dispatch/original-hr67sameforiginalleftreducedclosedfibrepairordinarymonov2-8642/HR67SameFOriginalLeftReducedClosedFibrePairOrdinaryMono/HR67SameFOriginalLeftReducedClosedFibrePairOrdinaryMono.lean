import HigherReconstruction.HR67SameFOriginalLeftReducedClosedFibrePair
import HigherReconstruction.HR67SameFClosedFibreChartReductionSpecCancel

/-! The actual V_ab projection to the original ordinary pair is a
monomorphism of schemes, not merely an injection of points. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMNativeBaseChangeAtlas
universe u
variable {X : Scheme.{u}} [CompactSpace X] {R : CommRingCat.{u}} [IsLocalRing R]
  (f : X ⟶ Spec R) (a b : Fin (nativeSameFFiniteAffineSize X))

theorem nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono :
    Mono (nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b) := by
  let D := nativeSameFOriginalClosedFibreAtlasData f
  let l := nativeSameFOriginalLeftReducedClosedFibrePair_left f a b
  let q := nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary f a b
  let r := nativeSameFOriginalReducedClosedFibrePairVertex_toOrdinary f a
  let p := newPairLeft D a b
  letI : Mono r := nativeSameFClosedFibreChartReductionSpec_mono f (nativeSameFFiniteAffineOpen X a)
  have H : IsPullback l q r p := nativeSameFOriginalLeftReducedClosedFibrePair_cartesian f a b
  change Mono q
  constructor
  intro Y m n h
  refine H.hom_ext ?_ h
  apply (cancel_mono r).mp
  have step (k : Y ⟶ nativeSameFOriginalLeftReducedClosedFibrePair f a b) :
      (k ≫ l) ≫ r = (k ≫ q) ≫ p := by
    calc
      _ = k ≫ (l ≫ r) := Category.assoc _ _ _
      _ = k ≫ (q ≫ p) := congrArg (fun w => k ≫ w) H.w
      _ = _ := (Category.assoc _ _ _).symm
  exact (step m).trans
    ((congrArg (fun k : Y ⟶ newPair D a b => k ≫ p) h).trans (step n).symm)

#print axioms nativeSameFOriginalLeftReducedClosedFibrePair_toOrdinary_mono
end HigherReconstruction.D5ActualAffine
end
