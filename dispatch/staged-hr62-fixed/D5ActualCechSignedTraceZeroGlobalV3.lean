import D5ActualCechSignedTraceComparison
import D5ActualCechOriginalHZeroAlgebra

/-! The zero cycles of the actual signed chart-ring covector
complex are the global sections of the same original End(T),
via the genuine degree-zero augmentation and the trace comparison. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
universe u
variable {X : Scheme.{u}} {m : ℕ} {U : Fin m → X.Opens} {T : X.Modules}
  {B : Type u} [CommRing B]

namespace NativeActualCechLocalizedFaces
variable (P : NativeActualCechLocalizedFaces U T) (a : B →+* chartRing (⊤ : X.Opens))

include P in
def actualDualZeroCycles :
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    Submodule B (Slots (NativeActualCechCovectorSlot U T) 0) := by
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  exact LinearMap.ker (P.signedTraceDualDelta a 0)

def traceZeroEquivOfActualGlobalEnd
    (cover : (⨆ i, U i) = ⊤)
    (overlap : ∀ s t : Intersection m 0,
      NativeOriginalAtlasOverlapData T (nativeActualCechZeroOpen U s) (nativeActualCechZeroOpen U t)) :
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
      fun s => nativeActualCechCovectorBaseModule a U T s
    End T ≃ₗ[B] ↥(P.actualDualZeroCycles a) := by
  letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  letI : ∀ s, Module B (NativeActualCechCovectorSlot U T s) :=
    fun s => nativeActualCechCovectorBaseModule a U T s
  let i := nativeActualCechOriginalAugmentation T U a
  let z := P.traceDegreeEquiv a 0
  let z₁ := P.traceDegreeEquiv a 1
  have rd (f : End T) : i f = originalEntry (U := U) (T := T) f :=
    funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  let j : End T →ₗ[B] ↥(P.actualDualZeroCycles a) :=
    (z.toLinearMap.comp i.toLinearMap).codRestrict _ (fun f => by
      change P.signedTraceDualDelta a 0 (z (i f)) = 0
      rw [P.traceSignedDelta_commute a 0 (i f), rd f]
      change z₁ (delta (P.nonemptyRestrictions a).asStrict.edges 0 (originalEntry (U := U) (T := T) f)) = 0
      rw [P.originalEntry_closed a f, map_zero])
  refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
  · intro f g eq
    have he : z (i f) = z (i g) := congrArg Subtype.val eq
    have hr := z.injective he
    rw [rd f, rd g] at hr
    exact P.originalEntry_injective a cover overlap hr
  · intro w
    let x := z.symm w.val
    have closeW : P.signedTraceDualDelta a 0 w.val = 0 := w.property
    have closeX : P.signedEndDelta a 0 x = 0 := by
      apply z₁.injective
      calc
        _ = P.signedTraceDualDelta a 0 (z x) := (P.traceSignedDelta_commute a 0 x).symm
        _ = 0 := by rw [show z x = w.val from z.apply_symm_apply w.val, closeW]
        _ = _ := (map_zero z₁).symm
    obtain ⟨f,hf⟩ := (P.originalEntry_exact a cover overlap x).mp closeX
    refine ⟨f,Subtype.ext ?_⟩
    change z (i f) = w.val
    rw [rd f,hf]
    exact z.apply_symm_apply w.val

end NativeActualCechLocalizedFaces

#print axioms NativeActualCechLocalizedFaces.actualDualZeroCycles
#print axioms NativeActualCechLocalizedFaces.traceZeroEquivOfActualGlobalEnd
end HigherReconstruction.D5ActualAffine
end
