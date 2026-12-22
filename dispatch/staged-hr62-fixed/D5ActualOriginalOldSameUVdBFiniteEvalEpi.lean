import D5ActualOriginalOldSameUVdBFiniteEvalAffineBasis
import D5ActualModuleEpiOfCoverSectionLifts

/-! The literal finite evaluation on T₀ is an epi of the actual
sheaves. Only actual affine-basis section preimages are used;
the top section map is not asserted surjective. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas HROriginalKMRawWholeDenseAgreement
open scoped BigOperators
universe u
variable (K : Type u) [Field K] [CharZero K] (U : (independentOldRawScheme K).Modules)
variable {r : ℕ}
local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U

theorem nativeD5OriginalOldSameUVdBFiniteEval_epi
    (p : Fin r → (T₀ ⟶ nativeStructureModule (literalSixChartScheme K)))
    (localRetracts : ∀ x : independentOldRawScheme K,
      ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
        Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))
    (spans : ∀ W ∈ nativeD5OriginalStacksAffineBasis K,
      ∀ l : chartSections W T₀ →ₗ[chartRing W] chartRing W,
        ∃ a : Fin r → chartRing W, ∀ x : chartSections W T₀,
          l x = ∑ i, a i * nativeActualFunctionalAt W (p i) x) :
    Epi (nativeActualFunctionalFiniteEvaluation p) := by
  let X := literalSixChartScheme K
  let B := nativeActualFunctionalFiniteSource T₀ r
  let E := nativeActualMeetEndModuleSheaf T₀
  let Φ : B ⟶ E := nativeActualFunctionalFiniteEvaluation p
  change Epi Φ
  constructor
  intro F a b eq
  apply SheafOfModules.hom_ext
  ext V y
  let I : Type u := {x : X // x ∈ V.unop}
  have windows (i : I) : ∃ W ∈ nativeD5OriginalStacksAffineBasis K, i.val ∈ W ∧ W ≤ V.unop :=
    nativeD5OriginalStacksAffineBasis_nbhd K V.unop i.val i.property
  choose W hW using windows
  let inc (i : I) : W i ≤ V.unop := (hW i).2.2
  have cover : V.unop ≤ ⨆ i : I, W i := by
    intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x,hx⟩, (hW ⟨x,hx⟩).2.1⟩
  refine nativeActualModuleSections_eq_of_restrictions F W V.unop inc cover
    (a.val.app V y) (b.val.app V y) ?_
  intro i
  let z : chartSections (W i) E := nativeActualSectionsRestriction V.unop (W i) (inc i) E y
  have onto := nativeD5OriginalOldSameUVdBFiniteEval_sectionSurj_on_affineBasis K U p localRetracts
    (W i) (hW i).1 (spans (W i) (hW i).1)
  obtain ⟨v, hv⟩ := onto z
  have cancelled : a.val.app (op (W i)) (Φ.val.app (op (W i)) v) =
      b.val.app (op (W i)) (Φ.val.app (op (W i)) v) :=
    congrArg (fun j : B ⟶ F => j.val.app (op (W i)) v) eq
  calc
    _ = a.val.app (op (W i)) z := (PresheafOfModules.naturality_apply a.val (homOfLE (inc i)).op y).symm
    _ = a.val.app (op (W i)) (Φ.val.app (op (W i)) v) :=
      congrArg (fun q : chartSections (W i) E => a.val.app (op (W i)) q) hv.symm
    _ = b.val.app (op (W i)) (Φ.val.app (op (W i)) v) := cancelled
    _ = b.val.app (op (W i)) z :=
      congrArg (fun q : chartSections (W i) E => b.val.app (op (W i)) q) hv
    _ = _ := PresheafOfModules.naturality_apply b.val (homOfLE (inc i)).op y

#print axioms nativeD5OriginalOldSameUVdBFiniteEval_epi
end HigherReconstruction.D5ActualAffine
end
