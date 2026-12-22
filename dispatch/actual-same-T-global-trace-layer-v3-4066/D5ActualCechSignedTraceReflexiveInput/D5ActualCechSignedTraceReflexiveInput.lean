import D5ActualCechSignedTraceZeroGlobal
import HigherReconstruction.D5GeoSelfDual

/-! Exact degree-zero interface for proper crepant Grothendieck
duality on the actual End(T): the input must be its global base
dual compared to the ZERO CYCLES of the independently real
chart-ring-dual signed Čech complex (not the base dual of a
Čech row). This file does not assert applicability or prove
the external duality theorem. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))

theorem reflexive_of_proper_duality_on_actual_trace_zero
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t))
    (fin : letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
      Module.Finite B (End T))
    (du : letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
      letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
        fun s => nativeActualCechCovectorBaseModule a U T s
      Nonempty (Module.Dual B (End T) ≃ₗ[B] ↥(P.actualDualZeroCycles a))) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    Module.IsReflexive B (End T) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module.Finite B (End T) := fin
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  obtain ⟨read⟩ := du
  exact Trace.reflexive ((P.traceZeroEquivOfActualGlobalEnd a cover overlap).trans read.symm)

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.reflexive_of_proper_duality_on_actual_trace_zero
end HigherReconstruction.D5ActualAffine
end
