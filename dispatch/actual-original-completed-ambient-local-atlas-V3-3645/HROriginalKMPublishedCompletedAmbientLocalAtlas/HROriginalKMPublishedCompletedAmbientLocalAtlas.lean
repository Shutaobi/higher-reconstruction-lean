import HROriginalKMNativeFreePolynomialBaseChange
import HROriginalKMNativeBaseChangeAtlasPair
import HROriginalKMRawAmbientAffineProduct
import HROriginalKMPublishedCompletedOverPolynomial
import HROriginalKMPublishedRawFrameCompletedSpec

/-! Actual completed projective ambient local atlas, on the very same
already checked old product of five original relative projective lines.
Each of its 32 local pullbacks is the genuine completed five-ratio chart,
over the exact named 3366 polynomial contraction arrow. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
open HROriginalKMMarkedAffineProduct HROriginalRawAmbientFiveFactor HROriginalKMPrincipalRingScheme
open HROriginalKMOriginalRawAmbientOpenRanges HROriginalKMOriginalRawAmbientGlue
open HROriginalKMOriginalRawAmbientOverPolynomial HROriginalKMOriginalRawGraphGlobalClosed
open HROriginalKMOriginalRawGraphIntoAmbient HROriginalKMRawAllExactPullbacks
open HROriginalKMNativeBaseChangeAtlas HROriginalPublishedRawFrameCompletedSpec
open HROriginalPublishedCompletedOverPolynomial HROriginalKMOriginalCompletedChartPushoutOverWire
open GenericDoubleRoot Weyl Singular
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

def completedAmbientBaseRead : HROriginalWireBase.Raw K →+* Local.BaseRing c :=
  (wireToActualCompletedTarget c i hi).comp (Ideal.Quotient.mk (HROriginalWireBase.EquationIdeal K))

theorem completedAmbientBaseRead_toPolynomial :
    exactSpecMap (completedAmbientBaseRead K c i hi) = publishedCompletionToOriginalPolynomial K c i hi := by
  rw [publishedCompletionToOriginalPolynomial, ← Category.assoc, publishedCompletedAdicWire_reads]
  simp only [completedAmbientBaseRead, originalWireSurfaceToPolynomial, exactSpecMap,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

abbrev completedAmbientLocal : Scheme.{u} := markedAffine (Local.BaseRing c) P1Slot

def completedAmbientLocalToOld : completedAmbientLocal K c ⟶ rawAmbientAffineSpec K :=
  exactSpecMap (MvPolynomial.map (completedAmbientBaseRead K c i hi) :
    MvPolynomial P1Slot (HROriginalWireBase.Raw K) →+* MvPolynomial P1Slot (Local.BaseRing c)) ≫
    (rawAmbientAffineProductIso K).inv

theorem completedAmbientLocal_cartesian (a : OriginalPublishedFrameIndex) :
    IsPullback (completedAmbientLocalToOld K c i hi) (markedAffineToBase (Local.BaseRing c) P1Slot)
      ((literalOriginalAmbientOpenCover K).f a ≫ originalRawAmbientToPolynomial K)
      (publishedCompletionToOriginalPolynomial K c i hi) := by
  change IsPullback (completedAmbientLocalToOld K c i hi) (markedAffineToBase (Local.BaseRing c) P1Slot)
    (literalOriginalRawAmbientIncl K (asOriginalRawProjectiveFrame a) ≫ originalRawAmbientToPolynomial K)
    (publishedCompletionToOriginalPolynomial K c i hi)
  rw [originalRawAmbientToPolynomial_reads, ← completedAmbientBaseRead_toPolynomial]
  have h := freePolynomial_baseChange_isPullback P1Slot (completedAmbientBaseRead K c i hi)
  refine h.of_iso (Iso.refl _) (rawAmbientAffineProductIso K).symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [completedAmbientLocalToOld, Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  · simp
  · simp only [Iso.refl_hom, Iso.symm_hom, Category.comp_id, rawAmbientAffineProductIso_invToBase]
  · simp

def completedOriginalAmbientChartData :
    ChartData (literalOriginalAmbientOpenCover K) (originalRawAmbientToPolynomial K)
      (publishedCompletionToOriginalPolynomial K c i hi) where
  chart := fun _ => completedAmbientLocal K c
  old := fun _ => completedAmbientLocalToOld K c i hi
  scalar := fun _ => markedAffineToBase (Local.BaseRing c) P1Slot
  localCartesian := completedAmbientLocal_cartesian K c i hi

#print axioms completedAmbientBaseRead_toPolynomial
#print axioms completedAmbientLocal_cartesian
#print axioms completedOriginalAmbientChartData

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedCompletedAmbient
