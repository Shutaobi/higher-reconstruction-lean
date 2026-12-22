import HigherReconstruction.DiagonalBRTVNativeKbRQuotientClass31
import HigherReconstruction.DiagonalBRTVNativeKbRepresentativeAddition31

/-! The original literal sum of bounded maps reads as the sum in the
actual R-linear degree-zero quotient. This does not presume an
additive structure on the existing K^b Hom. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
universe u
variable {R : Type u} [CommRing R] {A B : BoundedCoh R}

theorem actualNativeKbRChainCycle_add31 (f g : A ⟶ B) :
    actualNativeKbRChainCycleEquiv31 A B (actualNativeBoundedChainAdd31 f g) =
      actualNativeKbRChainCycleEquiv31 A B f + actualNativeKbRChainCycleEquiv31 A B g :=
  Subtype.ext rfl

theorem actualNativeKbRClassOfChain_add31 (f g : A ⟶ B) :
    actualNativeKbRClassOfChain31 (actualNativeBoundedChainAdd31 f g) =
      actualNativeKbRClassOfChain31 f + actualNativeKbRClassOfChain31 g := by
  calc
    _ = (actualNativeKbRBoundaries31 A B).mkQ
        (actualNativeKbRChainCycleEquiv31 A B f + actualNativeKbRChainCycleEquiv31 A B g) :=
      congrArg (fun c : ↥(actualNativeKbRCycles31 A B) =>
        (actualNativeKbRBoundaries31 A B).mkQ c) (actualNativeKbRChainCycle_add31 f g)
    _ = _ := map_add (actualNativeKbRBoundaries31 A B).mkQ _ _

#print axioms actualNativeKbRChainCycle_add31
#print axioms actualNativeKbRClassOfChain_add31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
