import HROriginalKMClosedFibreCechActualPairTest

/-! The reversed ordered pair of the original closed fibre is
compared by the actual two pullback projections. Contravariant
affine section reads give its ring equivalence. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal HROriginalKMAffineSpecRead
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedFibreReversePairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)
local instance closedFibreReverseChartRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)

variable (a b : Option (Fin 5))

private def publishedClosedFibrePairSwapMap :
    publishedCompletedNamedFibrePair K c i hi (residue c) a b ⟶
      publishedCompletedNamedFibrePair K c i hi (residue c) b a :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) b a).lift
    (publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b)
    (publishedCompletedNamedFibrePairFst K c i hi (residue c) a b)
    (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).w.symm

private theorem publishedClosedFibrePairSwapMap_fst :
    publishedClosedFibrePairSwapMap K c i hi a b ≫
      publishedCompletedNamedFibrePairFst K c i hi (residue c) b a =
      publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) b a).lift_fst _ _ _

private theorem publishedClosedFibrePairSwapMap_snd :
    publishedClosedFibrePairSwapMap K c i hi a b ≫
      publishedCompletedNamedFibrePairSnd K c i hi (residue c) b a =
      publishedCompletedNamedFibrePairFst K c i hi (residue c) a b :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) b a).lift_snd _ _ _

def publishedClosedFibrePairSwap :
    publishedCompletedNamedFibrePair K c i hi (residue c) a b ≅
      publishedCompletedNamedFibrePair K c i hi (residue c) b a where
  hom := publishedClosedFibrePairSwapMap K c i hi a b
  inv := publishedClosedFibrePairSwapMap K c i hi b a
  hom_inv_id := by
    apply (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).hom_ext
    · simp only [Category.assoc, publishedClosedFibrePairSwapMap_fst, publishedClosedFibrePairSwapMap_snd, Category.id_comp]
    · simp only [Category.assoc, publishedClosedFibrePairSwapMap_fst, publishedClosedFibrePairSwapMap_snd, Category.id_comp]
  inv_hom_id := by
    apply (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) b a).hom_ext
    · simp only [Category.assoc, publishedClosedFibrePairSwapMap_fst, publishedClosedFibrePairSwapMap_snd, Category.id_comp]
    · simp only [Category.assoc, publishedClosedFibrePairSwapMap_fst, publishedClosedFibrePairSwapMap_snd, Category.id_comp]

theorem publishedClosedFibrePairSwap_fst :
    (publishedClosedFibrePairSwap K c i hi a b).hom ≫
      publishedCompletedNamedFibrePairFst K c i hi (residue c) b a =
      publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b :=
  publishedClosedFibrePairSwapMap_fst K c i hi a b

private def actualAffineIsoRingIso {R S : CommRingCat.{u}} (e : Spec S ≅ Spec R) : R ≅ S where
  hom := nativeSpecMapRead e.hom
  inv := nativeSpecMapRead e.inv
  hom_inv_id := by
    rw [← nativeSpecMapRead_comp, e.inv_hom_id, ← Spec.map_id, nativeSpecMapRead_specMap]
  inv_hom_id := by
    rw [← nativeSpecMapRead_comp, e.hom_inv_id, ← Spec.map_id, nativeSpecMapRead_specMap]

def publishedClosedFibrePairSwapRing :
    originalSixFieldPair K c i hi (residue c) b a ≃+* originalSixFieldPair K c i hi (residue c) a b :=
  (actualAffineIsoRingIso (publishedClosedFibrePairSwap K c i hi a b)).commRingCatIsoToRingEquiv

theorem publishedClosedFibrePairSwapRing_fst (x : originalSixFieldWhole K c i hi (residue c) b) :
    publishedClosedFibrePairSwapRing K c i hi a b
      (originalSixFieldPairFst K c i hi (residue c) b a x) =
      originalSixFieldPairSnd K c i hi (residue c) a b x := by
  let e := publishedClosedFibrePairSwap K c i hi a b
  let l := originalSixFieldPairFst K c i hi (residue c) b a
  let r := originalSixFieldPairSnd K c i hi (residue c) a b
  have h : e.hom ≫ Spec.map (CommRingCat.ofHom l) = Spec.map (CommRingCat.ofHom r) :=
    publishedClosedFibrePairSwap_fst K c i hi a b
  have hp : nativeSpecMapRead (e.hom ≫ Spec.map (CommRingCat.ofHom l)) =
      nativeSpecMapRead (Spec.map (CommRingCat.ofHom r)) := congrArg nativeSpecMapRead h
  rw [nativeSpecMapRead_comp, nativeSpecMapRead_specMap, nativeSpecMapRead_specMap] at hp
  exact congrArg (fun t : CommRingCat.of (originalSixFieldWhole K c i hi (residue c) b) ⟶
        CommRingCat.of (originalSixFieldPair K c i hi (residue c) a b) => t.hom x) hp

#print axioms publishedClosedFibrePairSwap_fst
#print axioms publishedClosedFibrePairSwapRing_fst
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
