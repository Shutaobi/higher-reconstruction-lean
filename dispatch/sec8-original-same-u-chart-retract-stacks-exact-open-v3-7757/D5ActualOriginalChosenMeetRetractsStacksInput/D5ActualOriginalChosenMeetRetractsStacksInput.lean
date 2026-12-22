import D5ActualMeetFiniteStructureChartRetract
import D5ActualNamedOldChosenEndStacksInput

/-! The usual finite local direct-summand structure of the same old U
can be fed to the exact End QC and finite-projective checks. Here
the geometric input is a genuine family of local sheaf morphisms
and identities, not a positive Čech or derived vanishing premise. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalSecondSixthGlue HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
abbrev nativeD5OriginalChosenBundleOnLiteralSix : (literalSixChartScheme K).Modules :=
  NativeD5NamedOldGraphInput.nativeChosenBundle (nativeD5IndependentOldActualGraphInput K) U

variable (localRetracts : ∀ x : independentOldRawScheme K,
  ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
    Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))

local notation "T₀" => nativeD5OriginalChosenBundleOnLiteralSix K U
include localRetracts

theorem nativeD5OriginalOldChosenPointwise_of_meetRetracts :
    NativeActualTPointwiseSplit U (⊤ : (independentOldRawScheme K).Opens) := by
  apply nativeActualPointwiseSplit_of_meetRetracts
  intro x _
  obtain ⟨V,hV,n,P⟩ := localRetracts x
  exact ⟨V,le_top,hV,n,P⟩

theorem nativeD5OriginalChosenPointwise_of_oldMeetRetracts :
    NativeActualTPointwiseSplit T₀ (⊤ : (literalSixChartScheme K).Opens) := by
  intro x hx
  have h : x ∈ ⨆ a, nativeD5OriginalSixOrderedAtlas K a :=
    (nativeD5OriginalSixOrderedAtlas_cover K).symm ▸ hx
  obtain ⟨a,ha⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  obtain ⟨V,_,hxV,n,P⟩ := NativeD5NamedOldGraphInput.nativeChosenBundle_pointwise
    (nativeD5IndependentOldActualGraphInput K) U
    (nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts) a x ha
  exact ⟨V,le_top,hxV,n,P⟩

theorem nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts :
    nativeActualAffineQC (literalSixChartScheme K) (nativeActualMeetEndModuleSheaf T₀) :=
  nativeD5ActualOldChosenEndStacks_affineQC K U
    (nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts)

theorem nativeD5OriginalChosenTupleFiniteProjective_of_oldMeetRetracts
    {n : ℕ} (t : Fin (n + 1) → Fin 6) :
    let W := nativeD5OriginalCechTupleOpen K t
    Module.Finite (chartRing W) (chartSections W T₀) ∧
      Module.Projective (chartRing W) (chartSections W T₀) := by
  let W := nativeD5OriginalCechTupleOpen K t
  let P := nativeD5OriginalCechTupleSpecPresentation K t
  letI : IsOpenImmersion P.incl := P.isOpen
  have hr : P.incl.opensRange = W := by
    apply TopologicalSpace.Opens.ext
    change Set.range P.incl.base = W.carrier
    exact P.range
  have pt := (nativeD5OriginalChosenPointwise_of_oldMeetRetracts K U localRetracts).onSubopen
    (show P.incl.opensRange ≤ (⊤ : (literalSixChartScheme K).Opens) from le_top)
  let good : (literalSixChartScheme K).Opens → Prop := fun V =>
    Module.Finite (chartRing V) (chartSections V T₀) ∧
      Module.Projective (chartRing V) (chartSections V T₀)
  have hp : good P.incl.opensRange :=
    nativeActualChart_finiteProjective_of_pointwiseActualFrames P.incl T₀ pt
  change good W
  exact (congrArg good hr).mp hp

#print axioms nativeD5OriginalOldChosenPointwise_of_meetRetracts
#print axioms nativeD5OriginalChosenPointwise_of_oldMeetRetracts
#print axioms nativeD5OriginalChosenEndAffineQC_of_oldMeetRetracts
#print axioms nativeD5OriginalChosenTupleFiniteProjective_of_oldMeetRetracts
end HigherReconstruction.D5ActualAffine
end
