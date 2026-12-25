import HigherReconstruction.PaperJoins.Sec081ActualCompletedPublishedExactFromOwnTwoTensors
import HigherReconstruction.PaperJoins.Sec081ActualEndPositiveExtFromNamedCrepantGDAndSameTraceCech
import HigherReconstruction.PaperJoins.Sec081ActualZeroCartanEndSelfDualReflexiveFromNamedCrepantGD
import D5ActualCompletedEndFromGeometricDualityZero
import D5ActualContractionGammaHomNaturality

/-! Internal realization of the separately stated proper-coherence,
Stein-factor and proper-crepant-duality inputs. The natural scalar read
and trace-cycle correspondence are the actual existing maps. Positive
cohomology comparison only uses the original proved augmented row and
the named proper-crepant GD vanishing on its actual finite End. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.FiniteQuotient.Recognition.Periodic
open HROriginalPublishedCentralCut Moment.Transfer.GeometryMap.Reduction
universe u
set_option autoImplicit false

theorem actualTraceCochainNonempty81
    (B : Type u) [CommRing B] [IsNoetherianRing B] (n : ℕ)
    (M : Type u) [AddCommGroup M] [Module B M] [Module.Finite B M] :
    Nonempty (Depth.Trace.cochain B n M) := by
  induction n generalizing M with
  | zero =>
    rw [Depth.Trace.cochain]
    exact ⟨Quotient.mk _ ⟨0, by intro t; simp⟩⟩
  | succ n ih =>
    rw [Depth.Trace.cochain]
    exact ih (Depth.Trace.syz B M)

namespace NativeActualCechLocalizedFaces
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))

theorem actualTraceZeroFromSelfDual81
    (cover : (⨆ i,U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s)
        (nativeActualCechZeroOpen U t))
    (self : letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
      Nonempty (End T ≃ₗ[B] Module.Dual B (End T))) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s,Module B (NativeActualCechCovectorSlot U T s) := fun s =>
      nativeActualCechCovectorBaseModule a U T s
    Nonempty (Module.Dual B (End T) ≃ₗ[B] ↥(P.actualDualZeroCycles a)) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s,Module B (NativeActualCechCovectorSlot U T s) := fun s =>
    nativeActualCechCovectorBaseModule a U T s
  obtain ⟨e⟩ := self
  exact ⟨e.symm.trans (P.traceZeroEquivOfActualGlobalEnd a cover overlap)⟩

theorem actualPositiveGDFromAcyclicExtVanish81 [IsNoetherianRing B]
    (fin : letI := nativeActualGlobalEndBaseAlgebra a T; Module.Finite B (End T))
    (ex : ∀ n : ℕ,Function.Exact (P.signedEndDelta a n) (P.signedEndDelta a (n+1)))
    (v : letI := nativeActualGlobalEndBaseAlgebra a T
      letI := fin
      ∀ n : ℕ,Subsingleton (Depth.Trace.cochain B n (End T))) :
    P.NativeActualPositiveGrothendieckDualityInput81 a fin := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : Module.Finite B (End T) := fin
  letI : ∀ s,Module B (NativeActualCechCovectorSlot U T s) := fun s =>
    nativeActualCechCovectorBaseModule a U T s
  intro n
  letI : Subsingleton (Depth.Trace.cochain B n (End T)) := v n
  letI : Subsingleton (P.NativeActualSignedTracePositiveCoh81 a n) :=
    P.actualSignedTracePositiveCohVanishOnOwnEndRows81 a n (ex n)
  obtain ⟨x⟩ := actualTraceCochainNonempty81 B n (End T)
  let y : P.NativeActualSignedTracePositiveCoh81 a n := 0
  refine ⟨Equiv.mk (fun _ : Depth.Trace.cochain B n (End T) => y)
    (fun _ : P.NativeActualSignedTracePositiveCoh81 a n => x) ?_ ?_⟩
  · intro q
    exact Subsingleton.elim x q
  · intro q
    exact Subsingleton.elim y q
end NativeActualCechLocalizedFaces

theorem nativeD5PublishedCentralScalarFromTop81
    (K : Type u) [Field K] [CharZero K] (c i : K) (hi : i ^ 2 = -1)
    (topIso : IsIso (publishedCompletedCentralSurface_toCentral K c i hi).appTop) :
    Function.Bijective (nativeD5PublishedCentralGamma K c i hi) := by
  let π := publishedCompletedCentralSurface_toCentral K c i hi
  let E := nativeActualContractionGammaEquivOfTop π topIso
  have rd (x : centralRing K) :
      E x = nativeD5PublishedCentralGamma K c i hi x :=
    nativeActualContractionGammaEquivOfTop_reads π topIso x
  constructor
  · intro x y h
    exact E.injective ((rd x).trans (h.trans (rd y).symm))
  · intro y
    obtain ⟨x,h⟩ := E.surjective y
    exact ⟨x,(rd x).symm.trans h⟩

#print axioms actualTraceCochainNonempty81
#print axioms NativeActualCechLocalizedFaces.actualTraceZeroFromSelfDual81
#print axioms NativeActualCechLocalizedFaces.actualPositiveGDFromAcyclicExtVanish81
#print axioms nativeD5PublishedCentralScalarFromTop81
end HigherReconstruction.D5ActualAffine
end
