import D5ActualOriginalOldSameUVdBFiniteEvalAffineBasis
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualOriginalCechCochainLiftsOnWindows
import D5ActualOriginalCechCochainKernelFromSections
import D5ActualOriginalCechDegreeOneKernelCorrection

/-! The actual VdB finite evaluation and its actual kernel give a
degreewise exact sequence of the same ordered top cochain slots.
Surjectivity holds on the finitely supported affine windows only.
This is not a surjectivity assertion for global sections of E₀. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

variable (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))

theorem nativeD5OriginalOldSameUVdBFiniteEval_cochainSurj_on_affineBasis
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (spans : ∀ W ∈ nativeD5OriginalStacksAffineBasis K,
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x)
    (n : ℕ) :
    Function.Surjective
      (nativeD5OriginalCechCochainsOnMorphism K (nativeActualFunctionalFiniteEvaluation p) ⊤ n) := by
  apply nativeD5OriginalCechCochainsOnMorphism_surjective_of_windowSections K
    (nativeActualFunctionalFiniteEvaluation p) ⊤ n
  intro s
  have hs : s.val.Nonempty := Finset.card_pos.mp (by rw [s.property]; exact Nat.succ_pos n)
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  have eqW : nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val = W := by
    simp only [W, nativeD5OriginalCechWindow, top_inf_eq]
  let P := nativeD5OriginalFiniteFaceSpecPresentation K s.val hs
  have Q : NativeActualSpecOpenPresentation W := eqW ▸ P
  have affine : W ∈ nativeD5OriginalStacksAffineBasis K := ⟨Q⟩
  exact nativeD5OriginalOldSameUVdBFiniteEval_sectionSurj_on_affineBasis K U p localRetracts W affine
    (spans W affine)

theorem nativeD5OriginalOldSameUVdBFiniteEval_cochainsExact (n : ℕ) :
    let φ := nativeActualFunctionalFiniteEvaluation p
    Function.Exact (nativeD5OriginalCechCochainsOnMorphism K (kernel.ι φ) ⊤ n)
      (nativeD5OriginalCechCochainsOnMorphism K φ ⊤ n) := by
  let φ := nativeActualFunctionalFiniteEvaluation p
  intro x
  constructor
  · exact nativeD5OriginalCechCochainsOnMorphism_kernel_preimage K φ ⊤ n x
  · rintro ⟨y, rfl⟩
    exact nativeD5OriginalCechCochainsOnMorphism_kernel_comp_zero K φ ⊤ n y

theorem nativeD5OriginalOldSameUVdBFiniteEval_cochainKernel_injective (n : ℕ) :
    let φ := nativeActualFunctionalFiniteEvaluation p
    Function.Injective (nativeD5OriginalCechCochainsOnMorphism K (kernel.ι φ) ⊤ n) :=
  nativeD5OriginalCechCochainsOnMorphism_injective_of_mono K
    (kernel.ι (nativeActualFunctionalFiniteEvaluation p)) ⊤ n

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_cochainSurj_on_affineBasis
#print axioms nativeD5OriginalOldSameUVdBFiniteEval_cochainsExact
#print axioms nativeD5OriginalOldSameUVdBFiniteEval_cochainKernel_injective
end HigherReconstruction.D5ActualAffine
end
