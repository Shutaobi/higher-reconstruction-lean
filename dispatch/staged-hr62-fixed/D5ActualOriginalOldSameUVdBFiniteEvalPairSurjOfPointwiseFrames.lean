import D5ActualOriginalChosenMeetRetractsStacksInput
import D5ActualOriginalFiniteFaceSpecPresentation
import D5ActualFunctionalFiniteEvaluationSurjOfPointwiseFrames
import D5ActualOriginalCechCochainLiftsOnWindows

/-! The two-chart-window part of VdB evaluation on the original
ordered six cover, using the actual finite-face Spec presentations.
Local frames of the same old U suffice: no full affine natural
frame is asserted from an algebraic finite-projective split. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Cech
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u

variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUVdBFiniteEval_cochainOne_surjective_of_oldMeetRetracts
    (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (spans : ∀ s : Intersection 6 1,
      let W := nativeD5OriginalCechWindow K ⊤ s.val
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x) :
    Function.Surjective
      (fun c : NativeD5OriginalCechSectionSlots K (nativeActualFunctionalFiniteSource T₀ r) ⊤ 1 =>
        nativeD5OriginalCechCochainsOnMorphism K (nativeActualFunctionalFiniteEvaluation p) ⊤ 1 c) := by
  apply nativeD5OriginalCechCochainsOnMorphism_surjective_of_windowSections K
    (nativeActualFunctionalFiniteEvaluation p) ⊤ 1
  intro s
  have hs : s.val.Nonempty := Finset.card_pos.mp (by simpa only [s.property] using (by decide : 0 < (1 : ℕ) + 1))
  let P := nativeD5OriginalFiniteFaceSpecPresentation K s.val hs
  letI : IsOpenImmersion P.incl := P.isOpen
  let W := nativeD5OriginalCechWindow K ⊤ s.val
  have eqW : P.incl.opensRange = W := by
    calc
      _ = nativeAtlasFiniteIntersection (nativeD5OriginalSixOrderedAtlas K) s.val :=
        nativeD5OriginalFiniteFaceSpecPresentation_opensRange K s.val hs
      _ = W := by simp only [W, nativeD5OriginalCechWindow, top_inf_eq]
  let pt := nativeD5OriginalChosenPointwise_of_oldMeetRetracts K U localRetracts
  let G (V : (literalSixChartScheme K).Opens) : Prop :=
    ∀ l : chartSections V T₀ →ₗ[chartRing V] chartRing V,
      ∃ a : Fin r → chartRing V, ∀ x : chartSections V T₀,
        l x = ∑ i, a i * nativeActualFunctionalAt V (p i) x
  have gen : G P.incl.opensRange := (congrArg G eqW).mpr (spans s)
  let S (V : (literalSixChartScheme K).Opens) : Prop :=
    Function.Surjective (fun z : chartSections V (nativeActualFunctionalFiniteSource T₀ r) =>
      (nativeActualFunctionalFiniteEvaluation p).val.app (op V) z)
  have hS : S P.incl.opensRange :=
    nativeActualFunctionalFiniteEvaluation_sectionSurj_of_pointwiseFrames (j := P.incl) p
      (pt.onSubopen (show P.incl.opensRange ≤ (⊤ : (literalSixChartScheme K).Opens) from le_top)) gen
  exact (congrArg S eqW).mp hS

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_cochainOne_surjective_of_oldMeetRetracts
end HigherReconstruction.D5ActualAffine
end
