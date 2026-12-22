import HigherReconstruction.PaperJoins.Sec051OriginalSyzygyBasisIndependent
import HigherReconstruction.PaperJoins.Sec051OriginalFullStableCoefficient
import HigherReconstruction.PaperJoins.Sec051NativeOriginalOuterFull
import HigherReconstruction.PaperJoins.Sec051NativeFrameQuotientMaps

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC
open HigherReconstruction.OriginalSyzygyQuotientPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC

universe u
variable (K R M : Type u) [Field K] [CommRing R] [Algebra K R]
    [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
variable {I J : Type u} [Fintype I] [Fintype J]

/-- The two original maps keep the same tensor; only their kernel proofs differ.
The coordinate basis from the original source may then be replaced by any basis. -/
theorem originalFullStable_anyBasis (p : (I → R) →ₗ[R] M) (hp : Function.Surjective p)
    (C : Module.Basis J R (I → R))
    (z : HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full
      ((FiniteQuotient.Standard.C R M).data K)) (-1)) :
    originalFullStableCoefficient (R:=R) (M:=M) (k:=K) (I:=I) p hp z =
      (stableEquiv R M C p hp).symm (originalFullTensor K R M z) := by
  let B : Module.Basis I R (I → R) :=
    Module.Basis.ofEquivFun (LinearEquiv.refl R (I → R))
  have h : originalFullStableCoefficient (R:=R) (M:=M) (k:=K) (I:=I) p hp z =
      (stableEquiv R M B p hp).symm (originalFullTensor K R M z) := rfl
  exact h.trans (stableEquiv_symm_basisIndependent R M B C p hp (originalFullTensor K R M z))

#print axioms originalFullStable_anyBasis
end HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC

namespace HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic Parity Through
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalStableCoefficientPC
open HigherReconstruction.PeifferBar.Adjoined.Modifying.OriginalOuterActionPC

/-- The native Order consumer and its original Fin n coordinate presentation
live in Type. The preceding change-of-basis theorem is polymorphic in Type u. -/
theorem originalFullStable_frameRead {K S R M : Type} [Field K] [CommRing S] [CommRing R]
    [Algebra S R] [Algebra K R] [AddCommGroup M] [Module S M] [Module R M]
    [Module K M] [IsScalarTower S R M] [IsScalarTower K R M]
    {m n : ℕ} {h : Hyp S R} {F : MF S h.w m n} (U : Frame F M)
    (z : HHPrimitive.COS.H (HigherReconstruction.PeifferBar.Adjoined.full
      ((FiniteQuotient.Standard.C R M).data K)) (-1)) :
    frameRead U (originalFullStableCoefficient (R:=R) (M:=M) (k:=K) (I:=Fin n)
      U.cover.p U.cover.onto z) = readEval U (originalFullTensor K R M z) :=
  congrArg (fun w : kernelStableModel R M (LinearMap.ker U.cover.p) => frameRead U w)
    (originalFullStable_anyBasis K R M U.cover.p U.cover.onto (coverBasis R n) z)

#print axioms originalFullStable_frameRead
end HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Frame.FrameBridgePC
end
