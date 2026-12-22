import HROriginalKMAffineCechTripleTests
import HROriginalKMClosedFibreCechAffineCocycle

/-! Ordinary affine triple Čech equations for the actual six
closed-fibre charts. The selected triple is an actual tensor
of the existing pair rings over their first chart, so each test
equation is precisely the usual restriction to that intersection. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre HROriginalKMClosedAdjacentVPair
open HROriginalKMOriginalFieldFibrePairs HROriginalKMSixArcPairPrincipal
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance actualClosedTriangleChartRing (a : Option (Fin 5)) :
    CommRing (originalSixFieldWhole K c i hi (residue c) a) :=
  originalChartFieldFibreCommRing c (originalSixSurfaceWhole K a) i hi (residue c)
local instance actualClosedTrianglePairRing (a b : Option (Fin 5)) :
    CommRing (originalSixFieldPair K c i hi (residue c) a b) :=
  originalChartFieldFibreCommRing c (originalSixSurfacePair K a b) i hi (residue c)

def publishedClosedFibreCechTriangle (a b d : Option (Fin 5)) :
    Diagram (publishedCompletedFieldFibre K c i hi (residue c)) where
  A := CommRingCat.of (originalSixFieldWhole K c i hi (residue c) a)
  B := CommRingCat.of (originalSixFieldWhole K c i hi (residue c) b)
  D := CommRingCat.of (originalSixFieldWhole K c i hi (residue c) d)
  AB := CommRingCat.of (originalSixFieldPair K c i hi (residue c) a b)
  AD := CommRingCat.of (originalSixFieldPair K c i hi (residue c) a d)
  BD := CommRingCat.of (originalSixFieldPair K c i hi (residue c) b d)
  iA := publishedCompletedNamedFibreChartIncl K c i hi (residue c) a
  iB := publishedCompletedNamedFibreChartIncl K c i hi (residue c) b
  iD := publishedCompletedNamedFibreChartIncl K c i hi (residue c) d
  abA := publishedCompletedNamedFibrePairFst K c i hi (residue c) a b
  abB := publishedCompletedNamedFibrePairSnd K c i hi (residue c) a b
  adA := publishedCompletedNamedFibrePairFst K c i hi (residue c) a d
  adD := publishedCompletedNamedFibrePairSnd K c i hi (residue c) a d
  bdB := publishedCompletedNamedFibrePairFst K c i hi (residue c) b d
  bdD := publishedCompletedNamedFibrePairSnd K c i hi (residue c) b d
  pbAB := publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a b
  pbAD := publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) a d
  pbBD := publishedCompletedNamedFibrePair_isPullback K c i hi (residue c) b d

def PublishedClosedFibreNativeTripleCocycle (z : ActualClosedFibreCechOne K c i hi) : Prop :=
  (∀ (a b d : Fin 5) (hab : a<b) (hbd : b<d),
    (publishedClosedFibreCechTriangle K c i hi (some a) (some b) (some d)).NativeTripleEquation
      (z.vv a b hab) (z.vv b d hbd) (z.vv a d (lt_trans hab hbd))) ∧
  (∀ (a b : Fin 5) (hab : a<b),
    (publishedClosedFibreCechTriangle K c i hi (some a) (some b) none).NativeTripleEquation
      (z.vv a b hab) (z.sixth b) (z.sixth a))

theorem publishedClosedFibreNativeTripleCocycle_iff_affine (z : ActualClosedFibreCechOne K c i hi) :
    PublishedClosedFibreNativeTripleCocycle K c i hi z ↔ PublishedClosedFibreAffineCocycle K c i hi z := by
  constructor
  · intro hz
    refine ⟨?_,?_⟩
    · intro a b d hab hbd
      exact ((publishedClosedFibreCechTriangle K c i hi (some a) (some b) (some d)).testTripleEquation_iff
        (z.vv a b hab) (z.vv b d hbd) (z.vv a d (lt_trans hab hbd))).mpr (hz.1 a b d hab hbd)
    · intro a b hab
      exact ((publishedClosedFibreCechTriangle K c i hi (some a) (some b) none).testTripleEquation_iff
        (z.vv a b hab) (z.sixth b) (z.sixth a)).mpr (hz.2 a b hab)
  · intro hz
    refine ⟨?_,?_⟩
    · intro a b d hab hbd
      exact ((publishedClosedFibreCechTriangle K c i hi (some a) (some b) (some d)).testTripleEquation_iff
        (z.vv a b hab) (z.vv b d hbd) (z.vv a d (lt_trans hab hbd))).mp (hz.vv a b d hab hbd)
    · intro a b hab
      exact ((publishedClosedFibreCechTriangle K c i hi (some a) (some b) none).testTripleEquation_iff
        (z.vv a b hab) (z.sixth b) (z.sixth a)).mp (hz.toSixth a b hab)

#print axioms publishedClosedFibreCechTriangle
#print axioms publishedClosedFibreNativeTripleCocycle_iff_affine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
