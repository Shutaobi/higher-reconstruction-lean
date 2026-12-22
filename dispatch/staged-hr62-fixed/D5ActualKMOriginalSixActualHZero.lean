import D5ActualKMOriginalSixCechFixture
import D5ActualChartStructureBaseRead
import D5ActualCechOriginalHZeroAlgebra

/-! The ordinary H⁰ of the literal six-chart Čech complex is the global
End of the same T on that literal scheme. The scalar is obtained from
the same original Cartan morphism. Pointwise triviality of that very T
is still required; this does not assert higher Ext comparison. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalActualSix_hZero_is_same_global_end
    (T : (literalSixChartScheme K).Modules)
    (pointT : ∀ i, NativeActualTPointwiseSplit T (originalActualSixFinOpens K i)) :
    let U := originalActualSixFinOpens K
    let B := OriginalParameters K
    let a := nativeActualStructureBaseHom (originalActualSixToCartan K)
    let P := originalActualSixFinCechFaces K T pointT
    letI : Algebra B (End T) := nativeActualGlobalEndBaseAlgebra a T
    letI : ∀ s, Algebra B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
    let i := nativeActualCechOriginalAugmentation T U a
    let r := (P.nonemptyRestrictions a).asStrict.edges
    (∀ z, z ∈ i.range ↔ delta r 0 z = 0) ∧
    ∃ e : End T ≃ₐ[B] i.range, ∀ f, (e f : Slots (NativeActualCechEndSlot U T) 0) = i f := by
  exact (originalActualSixFinCechFaces K T pointT).originalHZero_algebra_from_actual_cover
    (nativeActualStructureBaseHom (originalActualSixToCartan K))
    (originalActualSixFinOpens_cover K) (originalActualSixFinZeroOverlap K T pointT)

#print axioms originalActualSix_hZero_is_same_global_end
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
