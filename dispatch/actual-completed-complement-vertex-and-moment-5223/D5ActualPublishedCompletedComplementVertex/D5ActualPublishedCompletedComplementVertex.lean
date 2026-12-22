import D5ActualPublishedCompletedMarkedComplementScalars
import D5ActualContractionGlobalComplementMarkedSummand
import D5ActualMarkedModuleSummandEqualizer

/-! A true marked vertex of the chosen completed bundle acts on
the literal marked complement of its global sections. Its sheaf
summand is constructed from this idempotent itself. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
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
local notation "R₀" => Local.BaseRing c
local notation "M₀" => NativeD5PublishedCompletedMarkedComplement K c i hi j p split

def nativeD5PublishedCompletedComplementVertex
    (e : End T) (he : e ≫ e = e) (orth : e ≫ (p ≫ j) = 0) :
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    Module.End R₀ M₀ := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  let q := publishedIndependentCompletedContraction K c i hi
  let hq := nativeD5PublishedCompletedAppTop_isIso K c i hi
  let E := NativeActualMarkedModuleSummand.ofActualIdempotent e he
  exact (nativeActualContractionMarkedSummandToComplement q hq j p split E orth).comp
    (nativeActualContractionComplementToMarkedSummand q hq j p split E)

theorem nativeD5PublishedCompletedComplementVertex_reads
    (e : End T) (he : e ≫ e = e) (orth : e ≫ (p ≫ j) = 0) (x : M₀) :
    let a := nativeActualContractionGammaHom (publishedIndependentCompletedContraction K c i hi)
    letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
    ((nativeD5PublishedCompletedComplementVertex K c i hi j p split e he orth x) :
      NativeActualGlobalSections T) = nativeActualGlobalEndPush a T e x.1 := by
  letI : Module R₀ M₀ := nativeD5PublishedCompletedComplementModule K c i hi j p split
  exact nativeActualContractionMarkedSummand_complement_mark
    (publishedIndependentCompletedContraction K c i hi)
    (nativeD5PublishedCompletedAppTop_isIso K c i hi)
    j p split (NativeActualMarkedModuleSummand.ofActualIdempotent e he) orth x

#print axioms nativeD5PublishedCompletedComplementVertex
#print axioms nativeD5PublishedCompletedComplementVertex_reads
end HigherReconstruction.D5ActualAffine
end
