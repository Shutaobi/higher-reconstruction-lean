import D5ActualPublishedCentralCechHZero
import D5ActualCechSignedTraceReflexiveInput

/-! Proper crepant Grothendieck duality in degree zero on the same V₀
of the original zero-Cartan path. The dual is the actual global End base
dual and the trace cycles are from its original six ordered affine opens,
not an unrelated module. The degree-zero comparison itself is the named
literature input: proper crepant duality for the du Val minimal
resolution, applied to the same locally free End sheaf. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000

variable (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
variable (V₀ : (publishedCompletedCentralSurface K c i hi).Modules)
variable (point : ∀ a,NativeActualTPointwiseSplit V₀ (nativeD5PublishedCentralOrderedAtlas K c i hi a))

def NativeD5PublishedCentralTraceZeroGD81 : Prop :=
  letI : Algebra (centralRing K) (End V₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI : ∀ s,Module (centralRing K) (NativeActualCechCovectorSlot
      (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀ s) := fun s =>
    nativeActualCechCovectorBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀ s
  Nonempty (Module.Dual (centralRing K) (End V₀) ≃ₗ[centralRing K]
    ↥((nativeD5PublishedCentralCechFaces K c i hi V₀ point).actualDualZeroCycles
      (nativeD5PublishedCentralGamma K c i hi)))

def nativeD5PublishedCentralActualEndSelfDualOfGD81
    (zeroGD : NativeD5PublishedCentralTraceZeroGD81 K c i hi V₀ point) :
    letI : Algebra (centralRing K) (End V₀) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    End V₀ ≃ₗ[centralRing K] Module.Dual (centralRing K) (End V₀) := by
  letI : Algebra (centralRing K) (End V₀) :=
    nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
  letI : ∀ s,Module (centralRing K) (NativeActualCechCovectorSlot
      (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀ s) := fun s =>
    nativeActualCechCovectorBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (nativeD5PublishedCentralOrderedAtlas K c i hi) V₀ s
  let Q := nativeD5PublishedCentralCechFaces K c i hi V₀ point
  let α := nativeD5PublishedCentralGamma K c i hi
  let d : Module.Dual (centralRing K) (End V₀) ≃ₗ[centralRing K]
      ↥(Q.actualDualZeroCycles α) := Classical.choice zeroGD
  exact (Q.traceZeroEquivOfActualGlobalEnd α
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ point)).trans d.symm

theorem nativeD5PublishedCentralActualEndReflexiveOfGD81
    (fin : letI : Algebra (centralRing K) (End V₀) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
      Module.Finite (centralRing K) (End V₀))
    (zeroGD : NativeD5PublishedCentralTraceZeroGD81 K c i hi V₀ point) :
    letI : Algebra (centralRing K) (End V₀) :=
      nativeActualGlobalEndBaseAlgebra (nativeD5PublishedCentralGamma K c i hi) V₀
    Module.IsReflexive (centralRing K) (End V₀) := by
  exact (nativeD5PublishedCentralCechFaces K c i hi V₀ point).reflexive_of_proper_duality_on_actual_trace_zero
    (nativeD5PublishedCentralGamma K c i hi)
    (nativeD5PublishedCentralOrderedAtlas_cover K c i hi)
    (nativeD5PublishedCentralCechZeroOverlap K c i hi V₀ point) fin zeroGD

#print axioms NativeD5PublishedCentralTraceZeroGD81
#print axioms nativeD5PublishedCentralActualEndSelfDualOfGD81
#print axioms nativeD5PublishedCentralActualEndReflexiveOfGD81
end HigherReconstruction.D5ActualAffine
end
