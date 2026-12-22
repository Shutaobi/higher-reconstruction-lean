import D5ActualOriginalSixAugmentedFromTilting

/-! For original augmented End exactness, only positive self-Ext
vanishing is needed. Generation of all sheaf-derived objects is not
a hypothesis. This is an ordinary verifier of the supplied exact
derived comparison, not a construction of the latter. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open NativeActualCechLocalizedFaces
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMOriginalCartanBase
universe u
variable (K : Type u) [Field K] [CharZero K]

theorem nativeD5OriginalSixAugmented_fromSamePositiveExt
    (T : (literalSixChartScheme K).Modules)
    (point : ∀ a, NativeActualTPointwiseSplit T (nativeD5OriginalSixOrderedAtlas K a))
    {D : Type*} [Category D] (embed : (literalSixChartScheme K).Modules ⥤ D) {S : ℤ → D ⥤ D}
    (extZero : ∀ n : ℕ, Subsingleton (embed.obj T ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T)))
    (compare :
      let U := nativeD5OriginalSixOrderedAtlas K
      let P := nativeD5OriginalSixLocalizedFaces K T point
      let a := nativeActualContractionGammaHom (nativeD5SixToActualCartan K)
      letI : ∀ s, Algebra (OriginalParameters K) (NativeActualCechEndSlot U T s) := fun s =>
        nativeActualEndOnOpenBaseAlgebra a (nativeAtlasFiniteIntersection U s) T
      let r := (P.nonemptyRestrictions a).asStrict.edges
      ∀ n : ℕ, (embed.obj T ⟶ (S ((n : ℤ) + 1)).obj (embed.obj T)) ≃
        positive (delta r 0) (fun k => delta r (k+1)) n) :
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
  have pos (n : ℕ) : Subsingleton (positive (delta r 0) (fun k => delta r (k+1)) n) :=
    (Equiv.subsingleton_congr (compare n)).mp (extZero n)
  exact ⟨inj, zero, actualExact_from_cohomology_subsingleton (P.actualCech_delta_square a 0) (pos 0),
    fun n => actualExact_from_cohomology_subsingleton (P.actualCech_delta_square a (n+1)) (pos (n+1))⟩

#print axioms nativeD5OriginalSixAugmented_fromSamePositiveExt
end HigherReconstruction.D5ActualAffine
end
