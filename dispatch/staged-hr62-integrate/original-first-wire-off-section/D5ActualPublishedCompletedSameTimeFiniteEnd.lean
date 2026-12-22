import D5ActualTransportGlobalEndLinear
import D5ActualPublishedCompletedMarkedDeleteFromNamedDuality
import D5ActualPublishedCompletedSameTimeBasicFrame

/-! Use the *one* finite-End hypothesis already attached to the native
trace packet. The scalar-linear transport over the actual completed
target transfers it to the very End used in the marked central cut. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedGlued
open HROriginalKMSixCompletedContraction
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)
local notation "R₀" => Local.BaseRing c
local notation "πn" => originalSixCompletedContraction K c i hi
local notation "πp" => publishedIndependentCompletedContraction K c i hi

include split in
theorem nativeD5PublishedCompleted_sameTimeFiniteEnd_of_named_traceZero :
    NativeD5PublishedActualCompletedEndFinite K c i hi T := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  let TN := (nativeActualBundleTransportAlongIso e).obj T
  letI : Algebra R₀ (End TN) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom πn) TN
  letI : Algebra R₀ (End T) :=
    nativeActualGlobalEndBaseAlgebra (nativeActualContractionGammaHom πp) T
  letI : Module.Finite R₀ (End TN) := D.finiteEnd
  have hπ : e.inv ≫ πn = πp := by
    have he : e.hom ≫ πp = πn := nativeToPublishedIndependentCompleted_reads_contraction K c i hi
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hp := nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j p split D
  let l : End T ≃ₗ[R₀] End TN :=
    nativeActualTransportGlobalEndLinear e πn πp hπ T hp.1
  exact Module.Finite.of_surjective l.symm.toLinearMap l.symm.surjective

#print axioms nativeD5PublishedCompleted_sameTimeFiniteEnd_of_named_traceZero
end HigherReconstruction.D5ActualAffine
end
