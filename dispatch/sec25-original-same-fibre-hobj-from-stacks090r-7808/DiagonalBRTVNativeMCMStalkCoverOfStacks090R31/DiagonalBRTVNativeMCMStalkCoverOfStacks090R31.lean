import HigherReconstruction.DiagonalBRTVNativeMCMStalkCoverOfBaseDepth31
import HigherReconstruction.DiagonalBRTVNativeFibreBaseDepthStacks090R31

/-! Apply the named original-equation regular-list extension to the
same affine Fibre and use the actual native MCM object cover proof.
There is no object-cover or base-depth hypothesis in this interface. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian SYStalk.OmegaCup31
universe u
variable {k I R : Type u} [Field k] [Fintype I] [CommRing R] [IsLocalRing R] [Algebra k R]
variable {F : P k I}

theorem actualNativeSecondDerivedMCMStalkCover_of_Stacks090R31 (s : Fibre k R F)
    (a : Affine F) (d : ℕ) (hcard : Fintype.card I = d+1)
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I)) :
    SecondDerivedMCMStalkCover31 R d :=
  actualNativeSecondDerivedMCMStalkCover_of_baseDepth31 s a d hcard
    (actualNativeFibreBaseDepth_of_Stacks090R31 s a d hcard hStacks)

#print axioms actualNativeSecondDerivedMCMStalkCover_of_Stacks090R31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
end
