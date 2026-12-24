import D5ActualTransportOriginalPointwiseFrames
import D5ActualRelativeSectionUnitUniversal

/-! Ordinary finite local freeness under pullback, only on units
proved to represent the actual inverse-image tensor functor.
The universal property is the already verified canonical-comparison
interface. The same chosen target sheaf B is not arbitrary: for each
g, its actual section unit must be canonical. Stacks 03DO(2) and 0BCI
in the natural local finite-structure-retract convention. No
independent on-atlas frames, flatness, or global free modules. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

/-- The usual preservation of finite local freeness by pullback,
with a verified universal unit characterizing the actual pullback
of A on Y. The source and target property is the same natural
local-frame property. -/
def NativeActualStacks03DOPullbackFrames81 : Prop :=
  ∀ (X Y : Scheme.{u}) (g : Y ⟶ X) (A : X.Modules) (B : Y.Modules)
    (η : NativeActualRelativeSectionUnit g A B),
    η.IsCanonicalPullbackUnit →
    NativeActualTPointwiseSplit A (⊤ : X.Opens) →
    NativeActualTPointwiseSplit B (⊤ : Y.Opens)

theorem nativeActualPointwiseFrames_of_canonicalPullback81
    (H : NativeActualStacks03DOPullbackFrames81.{u}) {g : Y ⟶ X}
    {A : X.Modules} {B : Y.Modules} (η : NativeActualRelativeSectionUnit g A B)
    (hη : η.IsCanonicalPullbackUnit) (hA : NativeActualTPointwiseSplit A (⊤ : X.Opens)) :
    NativeActualTPointwiseSplit B (⊤ : Y.Opens) :=
  H X Y g A B η hη hA

#print axioms nativeActualPointwiseFrames_of_canonicalPullback81
end HigherReconstruction.D5ActualAffine
end
