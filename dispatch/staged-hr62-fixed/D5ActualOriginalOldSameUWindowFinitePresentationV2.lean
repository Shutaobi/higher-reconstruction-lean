import Mathlib.Algebra.Module.FinitePresentation
import D5ActualOriginalChosenMeetRetractsStacksInput

/-! Finite presentation for the actual old U on an actual affine open of its
old graph scheme. This checks the source finiteness in the affine internal-Hom
formula (Stacks 01I8(3)), not a global section lifting theorem. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HROriginalKMIndependentOldRawAtlas
universe u

variable (K : Type u) [Field K] [CharZero K]
variable (U : (independentOldRawScheme K).Modules)
variable (localRetracts : ∀ x : independentOldRawScheme K,
  ∃ (V : (independentOldRawScheme K).Opens) (_ : x ∈ V) (n : ℕ),
    Nonempty (NativeActualMeetFiniteStructureRetract U V (Fin n)))

include localRetracts

theorem nativeD5OriginalOldSameUWindow_finiteProjective
    {W : (independentOldRawScheme K).Opens} (P : NativeActualSpecOpenPresentation W) :
    Module.Finite (chartRing W) (chartSections W U) ∧
      Module.Projective (chartRing W) (chartSections W U) := by
  letI : IsOpenImmersion P.incl := P.isOpen
  have hr : P.incl.opensRange = W := by
    apply TopologicalSpace.Opens.ext
    change Set.range P.incl.base = W.carrier
    exact P.range
  have pt := (nativeD5OriginalOldChosenPointwise_of_meetRetracts K U localRetracts).onSubopen
    (show P.incl.opensRange ≤ (⊤ : (independentOldRawScheme K).Opens) from le_top)
  let good : (independentOldRawScheme K).Opens → Prop := fun V =>
    Module.Finite (chartRing V) (chartSections V U) ∧
      Module.Projective (chartRing V) (chartSections V U)
  have hp : good P.incl.opensRange :=
    nativeActualChart_finiteProjective_of_pointwiseActualFrames P.incl U pt
  change good W
  exact (congrArg good hr).mp hp

theorem nativeD5OriginalOldSameUWindow_finitePresentation
    {W : (independentOldRawScheme K).Opens} (P : NativeActualSpecOpenPresentation W) :
    Module.FinitePresentation (chartRing W) (chartSections W U) := by
  have hp := nativeD5OriginalOldSameUWindow_finiteProjective K U localRetracts P
  letI : Module.Finite (chartRing W) (chartSections W U) := hp.1
  letI : Module.Projective (chartRing W) (chartSections W U) := hp.2
  exact Module.finitePresentation_of_projective (chartRing W) (chartSections W U)

#print axioms nativeD5OriginalOldSameUWindow_finiteProjective
#print axioms nativeD5OriginalOldSameUWindow_finitePresentation
end HigherReconstruction.D5ActualAffine
end
