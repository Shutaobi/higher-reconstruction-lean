import HROriginalKMAffineCechStructuralRecognition
import HROriginalKMClosedFibreNativeTripleCocycle
import HROriginalKMClosedFibreFiniteIntersectionAffine

/-! Actual named §8 closed-fibre inputs for the classical
affine-cover Čech/sheaf comparison. Both the coverage and
the original structure-sheaf face reads are unconditional. -/
open AlgebraicGeometry CategoryTheory
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
open GenericDoubleRoot Weyl Singular HROriginalChartFieldFibre
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.HROriginalKMAffineCechTriangle
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)

local instance publishedClosedCechOpenA (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iA :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) a
local instance publishedClosedCechOpenB (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iB :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) b
local instance publishedClosedCechOpenD (a b d : Option (Fin 5)) :
    IsOpenImmersion (publishedClosedFibreCechTriangle K c i hi a b d).iD :=
  publishedCompletedNamedFibreChart_open K c i hi (residue c) d

theorem publishedClosedFibreStructuralCechRecognition (a b d : Option (Fin 5)) :
    (publishedClosedFibreCechTriangle K c i hi a b d).StructuralCechRecognition :=
  (publishedClosedFibreCechTriangle K c i hi a b d).structuralCechRecognition

theorem publishedClosedFibreAffineCechCover
    (p : (publishedCompletedFieldFibre K c i hi (residue c))) :
    ∃ a : Option (Fin 5), p ∈ Set.range (publishedCompletedNamedFibreChartIncl K c i hi (residue c) a).base := by
  obtain ⟨a,q,hq⟩ := publishedCompletedNamedFibreChart_cover K c i hi (residue c) p
  exact ⟨a,q,hq⟩

theorem publishedClosedFibreAllNonemptyCechIntersectionsAffine (I : Finset (Option (Fin 5))) (hI : I.Nonempty) :
    ∃ R : CommRingCat.{u},
      Nonempty (Spec R ≅ (publishedClosedFibreFiniteOpen K c i hi I : Scheme.{u})) :=
  publishedClosedFibreFiniteOpen_affine K c i hi I hI

#print axioms publishedClosedFibreStructuralCechRecognition
#print axioms publishedClosedFibreAffineCechCover
#print axioms publishedClosedFibreAllNonemptyCechIntersectionsAffine
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalPublishedNamedFibre
