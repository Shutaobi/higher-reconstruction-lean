import D5ActualOriginalOldSameUVdBFiniteEvalKernelAffineQCV2
import D5ActualOriginalSixOldWireResidueFibreKrullDimensionV2

/-! Apply the old residue-fibre dimension proof on the literal map
carrying the same selected T₀ and its actual finite evaluation kernel.
This proves the QC and fibre-dimension hypotheses of Stacks 0E7D for
these concrete objects. Properness and the named cohomology
comparison are separate; no cohomological vanishing is an input. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
open HROriginalKMOriginalCartanBase HROriginalKMNamedSixFaithfulTarget
universe u
variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}

theorem nativeD5OriginalOldSameUVdBKernel_dimensionInputs
    (p : Fin r → (nativeD5OriginalChosenBundleOnLiteralSix K U ⟶
      nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (m : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin m)))
    (hBool : ∀ x : PrimeSpectrum (HROriginalWireBase.Surface K),
      Order.krullDim (PrimeSpectrum (MvPolynomial Bool (OriginalOldWireResidueField x))) ≤
        ((2 : ℕ) : WithBot ℕ∞)) :
    nativeActualAffineQC (literalSixChartScheme K) (kernel (nativeActualFunctionalFiniteEvaluation p)) ∧
      ∀ x : PrimeSpectrum (HROriginalWireBase.Surface K),
        topologicalKrullDim (pullback (originalSixWireProjection K)
          (Spec.map (CommRingCat.ofHom (originalOldWireResidueRead x)))) ≤ 1 :=
  ⟨nativeD5OriginalOldSameUVdBFiniteEval_kernel_affineQC K U p localRetracts,
    fun x => originalSixWireResidueFibre_krullDim_le_one K x (hBool x)⟩

#print axioms nativeD5OriginalOldSameUVdBKernel_dimensionInputs
end HigherReconstruction.D5ActualAffine
end
