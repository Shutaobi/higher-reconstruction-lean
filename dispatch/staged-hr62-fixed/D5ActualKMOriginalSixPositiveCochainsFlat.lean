import D5ActualKMOriginalSixCechFixture
import D5ActualCechPositiveTermsFlatFromOriginalAtlas

/-! Positive terms of the literal six-chart Čech complex of the
same T's End are bounded and flat over the original Cartan base.
This supplies the geometric flat-term hypothesis of the arbitrary
first tensor step, not positive exactness. -/
noncomputable section

namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem originalActualSixEndCochains_bounded
    (T : (literalSixChartScheme K).Modules) :
    Bounded (Positive 6 (NativeActualCechEndSlot (originalActualSixFinOpens K) T)) :=
  positive_bounded 6 (NativeActualCechEndSlot (originalActualSixFinOpens K) T)

theorem originalActualSixPositiveEndTerms_flat
    (T : (literalSixChartScheme K).Modules)
    (pointT : ∀ i, NativeActualTPointwiseSplit T (originalActualSixFinOpens K i)) (n : ℕ) :
    let U := originalActualSixFinOpens K
    let B := OriginalParameters K
    let a := nativeActualStructureBaseHom (originalActualSixToCartan K)
    letI : ∀ s, Module B (NativeActualCechEndSlot U T s) := fun s =>
      nativeActualEndOnOpenBaseModule a (nativeAtlasFiniteIntersection U s) T
    Module.Flat B (Positive 6 (NativeActualCechEndSlot U T) n) := by
  letI : ∀ i : Fin 6, IsOpenImmersion (originalActualSixChartJ K (originalActualSixIndex i)) :=
    fun i => originalActualSixChartJ_open K (originalActualSixIndex i)
  exact nativeActualCechPositiveTerms_flat_of_originalPrincipalAtlas
    (originalActualSixFinCechFaces K T pointT) (originalActualSixToCartan K)
    (fun i => originalActualSixChartRing K (originalActualSixIndex i))
    (fun i => originalActualSixChartJ K (originalActualSixIndex i)) (fun _ => rfl)
    (fun i j => originalActualSixPairDenominator K (originalActualSixIndex i) (originalActualSixIndex j))
    (fun i j => originalActualSixPair_principal K (originalActualSixIndex i) (originalActualSixIndex j))
    (fun i => originalActualSixCartanMap K (originalActualSixIndex i))
    (fun i => originalActualSixCartan_square K (originalActualSixIndex i))
    (fun i => originalActualSixChartRing_flat K (originalActualSixIndex i)) n

#print axioms originalActualSixEndCochains_bounded
#print axioms originalActualSixPositiveEndTerms_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth.HROriginalSecondSixthCartanFlat
end
