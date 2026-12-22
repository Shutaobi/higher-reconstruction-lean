import D5ActualMeetEndModuleSheafAffinePairLocalization
import D5ActualSpecOpenPresentation

/-! Transfer the affine-pair localization theorem to an identified
open W' using its actual Spec presentation, transporting the
entire restriction-and-localization family along one equality. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X : Scheme.{u}} {A : CommRingCat.{u}}

theorem nativeActualMeetEndModuleSheaf_localizes_of_presentedPair
    (j : Spec A ⟶ X) [IsOpenImmersion j] (V : X.Opens) (P : NativeActualSpecOpenPresentation V)
    (h : V ≤ j.opensRange) (T : X.Modules) (point : NativeActualTPointwiseSplit T j.opensRange)
    (S : Submonoid (X.presheaf.obj (op j.opensRange)))
    (ringLoc : NativeActualRingLocalizes j.opensRange V h S)
    (modLoc : NativeActualModuleLocalizes j.opensRange V h T S) :
    NativeActualModuleLocalizes j.opensRange V h (nativeActualMeetEndModuleSheaf T) S := by
  let W := j.opensRange
  let k := P.incl
  letI : IsOpenImmersion k := P.isOpen
  have e : k.opensRange = V := by
    apply TopologicalSpace.Opens.ext
    exact P.range
  let Q (Z : X.Opens) : Prop := ∀ l : Z ≤ W,
    NativeActualRingLocalizes W Z l S → NativeActualModuleLocalizes W Z l T S →
    NativeActualModuleLocalizes W Z l (nativeActualMeetEndModuleSheaf T) S
  have source : Q k.opensRange := fun l r m =>
    nativeActualMeetEndModuleSheaf_localizes_of_affinePair j k l T point S r m
  have dest : Q V := e ▸ source
  exact dest h ringLoc modLoc

#print axioms nativeActualMeetEndModuleSheaf_localizes_of_presentedPair
end HigherReconstruction.D5ActualAffine
end
