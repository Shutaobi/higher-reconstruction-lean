import D5ActualOriginalEndSheafTopPositiveExactTransport
import D5ActualOriginalInitialSixCechOverlap
import D5ActualOriginalSixSpecChartScalars
import D5ActualCechSameCoverGlobalHZero
import D5ActualContractionGammaHomNaturality

/-! Assemble the literal old Cartan augmentation once the positive
cohomology of the actual same End sheaf is known to vanish. The
degree-zero entry and every deletion sign are fixed internally.
The comparison with derived Ext and Karmazyn vanishing are separate
named results for the original chosen bundle, not proved here. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open NativeActualCechLocalizedFaces
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixAugmented_fromEndSheafTopPositive
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    (positiveZero : ∀ n : ℕ, Subsingleton (nativeD5OriginalEndSheafTopPositiveCoh K T n)) :
    nativeActualOriginalAugmentedRow (nativeD5OriginalSixLocalizedFaces K T point)
      (nativeActualContractionGammaHom (nativeD5SixToActualCartan K)) := by
  let U := nativeD5OriginalSixOrderedAtlas K
  let P := nativeD5OriginalSixLocalizedFaces K T point
  let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
  letI : Algebra (OriginalParameters K) (End T) := nativeActualGlobalEndBaseAlgebra a T
  letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T s) := fun s =>
    nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
  let r := (P.nonemptyRestrictions a).asStrict.edges
  let i := (nativeActualCechOriginalAugmentation T U a).toLinearMap
  let cover := nativeD5OriginalSixOrderedAtlas_cover K
  let overlap := nativeD5OriginalSixCechZeroOverlap K T point
  have entry : (⇑i : End T → Slots (NativeActualCechEndSlot U T) 0) =
      originalEntry (U:=U) (T:=T) :=
    funext fun f => funext fun s => nativeActualCechOriginalAugmentation_reads T U a f s
  have inj : Function.Injective i := entry.symm ▸ P.originalEntry_injective a cover overlap
  have zero : Function.Exact i (delta r 0) := by
    rw [entry]
    exact P.originalEntry_exact a cover overlap
  have pos (n : ℕ) : Function.Exact (delta r n) (delta r (n + 1)) :=
    nativeD5OriginalEndSheafTopPositive_exact_on_original K T point a n (positiveZero n)
  exact ⟨inj, zero, pos 0, fun n => pos (n + 1)⟩

#print axioms nativeD5OriginalSixAugmented_fromEndSheafTopPositive
end HigherReconstruction.D5ActualAffine
end
