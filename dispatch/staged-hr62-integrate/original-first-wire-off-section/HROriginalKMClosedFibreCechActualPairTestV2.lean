import HROriginalKMClosedFibreCechLiftFromReduction
import HROriginalKMPublishedCompletedNamedFibrePair
import HROriginalKMAffineSpecRead

/-! Read a section of the actual ordered closed-fibre pair on an
arbitrary compatible affine test. This is the ring read of the
universal lift into the actual native pair, and recovers both
specified original projections. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalSecondChartOriginalSurface
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal HROriginalKMAffineSpecRead
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance closedFibreTestPairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)
local instance closedFibreTestChartRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)

variable {A : CommRingCat.{u}} {a b : Option (Fin 5)}
  (f : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) a)
  (g : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) b)
  (h : f ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) a =
       g ≫ publishedCompletedNamedFibreChartIncl K c i hi (residue c) b)

def publishedClosedFibrePairTest :
    Spec A ⟶ publishedCompletedNamedFibrePair K c i hi (residue c) a b :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).lift f g h

def publishedClosedFibrePairTestRead : originalSixFieldPair K c i hi (residue c) a b →+* A :=
  (nativeSpecMapRead (publishedClosedFibrePairTest K c i hi f g h)).hom

theorem publishedClosedFibrePairTest_fst :
    publishedClosedFibrePairTest K c i hi f g h ≫ publishedCompletedNamedFibrePairFst K c i hi (residue c) a b = f :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).lift_fst f g h

theorem publishedClosedFibrePairTest_snd :
    publishedClosedFibrePairTest K c i hi f g h ≫ publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b = g :=
  (publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b).lift_snd f g h

theorem publishedClosedFibrePairTestRead_fst :
    (publishedClosedFibrePairTestRead K c i hi f g h).comp
      (originalSixFieldPairFst K c i hi (residue c) a b) = (nativeSpecMapRead f).hom := by
  have e := congrArg (fun t : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) a =>
    nativeSpecMapRead t) (publishedClosedFibrePairTest_fst K c i hi f g h)
  change nativeSpecMapRead (publishedClosedFibrePairTest K c i hi f g h ≫
    publishedCompletedNamedFibrePairFst K c i hi (residue c) a b) = nativeSpecMapRead f at e
  rw [nativeSpecMapRead_comp] at e
  change nativeSpecMapRead (Spec.map (CommRingCat.ofHom (originalSixFieldPairFst K c i hi (residue c) a b))) ≫
    nativeSpecMapRead (publishedClosedFibrePairTest K c i hi f g h) = nativeSpecMapRead f at e
  rw [nativeSpecMapRead_specMap] at e
  exact congrArg (fun t : CommRingCat.of (originalSixFieldWhole K c i hi (residue c) a) ⟶ A => t.hom) e

theorem publishedClosedFibrePairTestRead_snd :
    (publishedClosedFibrePairTestRead K c i hi f g h).comp
      (originalSixFieldPairSnd K c i hi (residue c) a b) = (nativeSpecMapRead g).hom := by
  have e := congrArg (fun t : Spec A ⟶ publishedCompletedNamedFibreChart K c i hi (residue c) b =>
    nativeSpecMapRead t) (publishedClosedFibrePairTest_snd K c i hi f g h)
  change nativeSpecMapRead (publishedClosedFibrePairTest K c i hi f g h ≫
    publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b) = nativeSpecMapRead g at e
  rw [nativeSpecMapRead_comp] at e
  change nativeSpecMapRead (Spec.map (CommRingCat.ofHom (originalSixFieldPairSnd K c i hi (residue c) a b))) ≫
    nativeSpecMapRead (publishedClosedFibrePairTest K c i hi f g h) = nativeSpecMapRead g at e
  rw [nativeSpecMapRead_specMap] at e
  exact congrArg (fun t : CommRingCat.of (originalSixFieldWhole K c i hi (residue c) b) ⟶ A => t.hom) e

#print axioms publishedClosedFibrePairTestRead_fst
#print axioms publishedClosedFibrePairTestRead_snd
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
