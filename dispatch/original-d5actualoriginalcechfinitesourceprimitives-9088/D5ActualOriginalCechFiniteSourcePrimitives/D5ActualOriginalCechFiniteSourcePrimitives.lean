import D5ActualFunctionalFiniteSourceSectionReconstruct
import D5ActualOriginalCechSectionCoefficientMorphism

/-! Degree-one primitives extend from the same T to the very finite
biproduct used in evaluation. The proof sum uses its genuine
projections and inclusions on every original ordered window. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (T : (literalSixChartScheme K).Modules)
variable (V : (literalSixChartScheme K).Opens) (r : ℕ)

theorem nativeD5OriginalCechFiniteSource_cochainReconstruct (n : ℕ)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualFunctionalFiniteSource T r) V n) :
    (∑ i : Fin r, nativeD5OriginalCechCochainsOnMorphism K
      (nativeActualFunctionalFiniteSourceInclusion T i) V n
        (nativeD5OriginalCechCochainsOnMorphism K
          (nativeActualFunctionalFiniteSourceProjection T i) V n c)) = c := by
  funext s
  let W := nativeD5OriginalCechWindow K V s.val
  let B := nativeActualFunctionalFiniteSource T r
  let ev : NativeD5OriginalCechSectionSlots K B V n →+ chartSections W B :=
    { toFun := fun z => z s, map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (∑ i : Fin r, nativeD5OriginalCechCochainsOnMorphism K
    (nativeActualFunctionalFiniteSourceInclusion T i) V n
      (nativeD5OriginalCechCochainsOnMorphism K
        (nativeActualFunctionalFiniteSourceProjection T i) V n c)) = ev c
  rw [map_sum]
  exact nativeActualFunctionalFiniteSourceSection_reconstruct W (c s)

theorem nativeD5OriginalCechFiniteSource_degreeOne_primitives
    (base : ∀ z : NativeD5OriginalCechSectionSlots K T V 1,
      nativeD5OriginalCechSectionDifferential K T V 1 z = 0 →
        ∃ y : NativeD5OriginalCechSectionSlots K T V 0,
          nativeD5OriginalCechSectionDifferential K T V 0 y = z)
    (c : NativeD5OriginalCechSectionSlots K (nativeActualFunctionalFiniteSource T r) V 1)
    (hc : nativeD5OriginalCechSectionDifferential K
      (nativeActualFunctionalFiniteSource T r) V 1 c = 0) :
    ∃ b : NativeD5OriginalCechSectionSlots K (nativeActualFunctionalFiniteSource T r) V 0,
      nativeD5OriginalCechSectionDifferential K (nativeActualFunctionalFiniteSource T r) V 0 b = c := by
  let B := nativeActualFunctionalFiniteSource T r
  let p := fun i : Fin r => nativeActualFunctionalFiniteSourceProjection T i
  let j := fun i : Fin r => nativeActualFunctionalFiniteSourceInclusion T i
  let z (i : Fin r) := nativeD5OriginalCechCochainsOnMorphism K (p i) V 1 c
  have lift (i : Fin r) : ∃ y : NativeD5OriginalCechSectionSlots K T V 0,
      nativeD5OriginalCechSectionDifferential K T V 0 y = z i :=
    base (z i) (nativeD5OriginalCechCochainsOnMorphism_closed K (p i) V 1 c hc)
  choose b hb using lift
  let y (i : Fin r) : NativeD5OriginalCechSectionSlots K B V 0 :=
    nativeD5OriginalCechCochainsOnMorphism K (j i) V 0 (b i)
  let d := nativeD5OriginalCechSectionDifferential K B V 0
  refine ⟨∑ i : Fin r, y i, ?_⟩
  calc
    d (∑ i : Fin r, y i) = ∑ i : Fin r, d (y i) := map_sum d _ _
    _ = ∑ i : Fin r, nativeD5OriginalCechCochainsOnMorphism K (j i) V 1 (z i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        d (y i) = nativeD5OriginalCechCochainsOnMorphism K (j i) V 1
            (nativeD5OriginalCechSectionDifferential K T V 0 (b i)) :=
          (nativeD5OriginalCechCochainsOnMorphism_differential K (j i) V 0 (b i)).symm
        _ = nativeD5OriginalCechCochainsOnMorphism K (j i) V 1 (z i) :=
          congrArg (fun t : NativeD5OriginalCechSectionSlots K T V 1 =>
            nativeD5OriginalCechCochainsOnMorphism K (j i) V 1 t) (hb i)
    _ = c := nativeD5OriginalCechFiniteSource_cochainReconstruct K T V r 1 c

#print axioms nativeD5OriginalCechFiniteSource_cochainReconstruct
#print axioms nativeD5OriginalCechFiniteSource_degreeOne_primitives
end HigherReconstruction.D5ActualAffine
end
