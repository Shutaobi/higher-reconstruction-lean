import D5ActualOriginalOldSameUVdBFiniteEvalKernelAffineQCV2
import D5ActualOriginalCechStacksTupleAffine

/-! The quasi-coherence test needed in Stacks 01XD on every actual
tuple intersection, including repetitions. The affine chart is the
original prescribed Spec, not a new presentation. Its principal
section maps use the literal kernel of the same evaluation. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}

theorem nativeD5OriginalOldSameUVdBKernel_tuplePrincipalQC
    (p : Fin r → (nativeD5OriginalChosenBundleOnLiteralSix K U ⟶
      nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (m : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin m)))
    {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    let P := nativeD5OriginalCechTupleSpecPresentation K t
    let j := P.incl
    letI : IsOpenImmersion j := P.isOpen
    let Q := kernel (nativeActualFunctionalFiniteEvaluation p)
    j.opensRange = nativeD5OriginalCechTupleOpen K t ∧
      ∀ a : P.A, NativeActualModuleLocalizes j.opensRange
        (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a)
        Q (Submonoid.powers ((nativeActualChartRingIso j).inv a)) := by
  let P := nativeD5OriginalCechTupleSpecPresentation K t
  let j := P.incl
  letI : IsOpenImmersion j := P.isOpen
  let Q := kernel (nativeActualFunctionalFiniteEvaluation p)
  change j.opensRange = nativeD5OriginalCechTupleOpen K t ∧
      ∀ a : P.A, NativeActualModuleLocalizes j.opensRange
        (nativeActualChartBasicOpen j a) (nativeActualChartBasicOpen_le j a)
        Q (Submonoid.powers ((nativeActualChartRingIso j).inv a))
  constructor
  · apply TopologicalSpace.Opens.ext
    exact P.range
  · intro a
    have hQ : nativeActualAffineQC (literalSixChartScheme K) Q :=
      nativeD5OriginalOldSameUVdBFiniteEval_kernel_affineQC K U p localRetracts
    exact hQ j a

#print axioms nativeD5OriginalOldSameUVdBKernel_tuplePrincipalQC
end HigherReconstruction.D5ActualAffine
end
