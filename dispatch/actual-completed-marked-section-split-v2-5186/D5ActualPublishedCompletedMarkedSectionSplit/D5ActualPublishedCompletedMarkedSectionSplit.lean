import D5ActualPublishedCompletedAppTopIso
import D5ActualContractionGlobalFreeSplit

/-! Literal R_c-section module of the specified bundle on the independent
original completed model. Its marked complement is the kernel of its own
projection, not a substitute nonfree module. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)

def nativeD5PublishedCompletedMarkedSectionSplit :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    NativeActualFreeSectionSplit (Local.BaseRing c) (NativeActualGlobalSections T) :=
  nativeActualContractionGlobalFreeSplit (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedAppTop_isIso K c i hi) j p split

theorem nativeD5PublishedCompletedMarkedSectionSplit_reads_unit :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
    F.inc (1 : Local.BaseRing c) =
      j.val.app (op (⊤ : (publishedIndependentCompleted K c i hi).Opens))
        (1 : chartRing (⊤ : (publishedIndependentCompleted K c i hi).Opens)) := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  exact nativeActualContractionGlobalFreeSplit_reads_unit (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedAppTop_isIso K c i hi) j p split

theorem nativeD5PublishedCompletedMarkedSectionSplit_reads_free (r : Local.BaseRing c) :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
      nativeActualGlobalSectionBaseModule a T
    let F := nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split
    F.coordinates (F.inc r) = (r,0) := by
  let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
  letI : Module (Local.BaseRing c) (NativeActualGlobalSections T) :=
    nativeActualGlobalSectionBaseModule a T
  exact (nativeD5PublishedCompletedMarkedSectionSplit K c i hi j p split).coordinates_original_free r

#print axioms nativeD5PublishedCompletedMarkedSectionSplit
#print axioms nativeD5PublishedCompletedMarkedSectionSplit_reads_unit
#print axioms nativeD5PublishedCompletedMarkedSectionSplit_reads_free
end HigherReconstruction.D5ActualAffine
end
