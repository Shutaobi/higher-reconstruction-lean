import D5ActualPublishedCompletedEndPushFromNative
import D5ActualPublishedCompletedCanonicalDelete
import D5ActualCompletedEndFromGeometricDualityZero
import D5ActualBundleStructureIsoAlongIso

/-! Direct consumer of geometric zero-duality on the actual
transported bundle and the literal selected free summand. Its
projection and inclusion are transported through the fixed scheme
isomorphism. The named trace/finiteness inputs are exactly those of
the native six charts; none is replaced by assumed End bijectivity. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalPublishedIndependentCompleted HROriginalKMSixCompletedGlued
open HROriginalKMSixCompletedContraction HROriginalKMCompletedNoetherianInput
universe u
variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (T : (publishedIndependentCompleted K c i hi).Modules)

local notation "R₀" => Local.BaseRing c
local notation "γN" => nativeActualContractionGammaHom (originalSixCompletedContraction K c i hi)
local notation "F" => nativeActualBundleTransportAlongIso (nativeToPublishedIndependentCompleted K c i hi)
local notation "TN" => Functor.obj F T
local notation "UN" => nativeD5CompletedSixOrderedAtlas K c i hi

structure NativeD5PublishedCompletedExactTraceInputs where
  tag0316 : AdicCompletionNoetherian0316.{u}
  point : ∀ s, NativeActualTPointwiseSplit TN (UN s)
  finiteEnd :
    letI := nativeActualGlobalEndBaseAlgebra γN TN
    Module.Finite R₀ (End TN)
  traceZeroDuality :
    letI := nativeActualGlobalEndBaseAlgebra γN TN
    letI : ∀ s, Module R₀ (NativeActualCechCovectorSlot UN TN s) :=
      fun s => nativeActualCechCovectorBaseModule γN UN TN s
    Nonempty (Module.Dual R₀ (End TN) ≃ₗ[R₀]
      ↥(nativeD5CompletedActualTraceZeroCycles K c i hi TN point))

variable {T}
variable (j : nativeStructureModule (publishedIndependentCompleted K c i hi) ⟶ T)
  (p : T ⟶ nativeStructureModule (publishedIndependentCompleted K c i hi))
  (split : j ≫ p = 𝟙 _)
variable (D : NativeD5PublishedCompletedExactTraceInputs K c i hi T)

include split D in
theorem nativeD5PublishedCompletedEndPush_of_named_traceZero :
    NativeD5PublishedCompletedActualEndPushBijective K c i hi T := by
  let e := nativeToPublishedIndependentCompleted K c i hi
  let f := nativeActualBundleTransportAlongIso e
  let o := nativeActualBundleStructureIsoAlongIso e
  let jN := o.inv ≫ f.map j
  let pN := f.map p ≫ o.hom
  have sN : jN ≫ pN = 𝟙 _ := by
    calc
      _ = o.inv ≫ f.map (j ≫ p) ≫ o.hom := by
        simp only [jN, pN, Functor.map_comp, Category.assoc]
      _ = _ := by
        rw [split, CategoryTheory.Functor.map_id f (nativeStructureModule (publishedIndependentCompleted K c i hi)),
          Category.id_comp, o.inv_hom_id]
  apply nativeD5PublishedCompletedEndPush_from_native K c i hi T
  exact nativeD5CompletedEndPush_bijective_of_named_actual_duality_zero K c i hi D.tag0316
    TN D.point jN pN sN D.finiteEnd D.traceZeroDuality

def nativeD5PublishedCompletedCanonicalDelete_of_named_traceZero :=
  nativeD5PublishedCompletedCanonicalDeleteEquiv K c i hi j p split
    (nativeD5PublishedCompletedEndPush_of_named_traceZero K c i hi j p split D)

#print axioms nativeD5PublishedCompletedEndPush_of_named_traceZero
#print axioms nativeD5PublishedCompletedCanonicalDelete_of_named_traceZero
end HigherReconstruction.D5ActualAffine
end
