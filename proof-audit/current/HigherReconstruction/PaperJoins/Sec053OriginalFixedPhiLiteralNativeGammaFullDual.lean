import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiLiteralFullDualFromLHSelectedTorCOS
import HigherReconstruction.PaperJoins.Sec053ActualNativeGammaSameOrderLineBridge

/-! The exact original 5.3 algebraic iff, now on HH³ of the native intrinsic
full Γ_J dual in both original NCCR charts. Existing LH/Tor/COS and
literal full dual criterion is consumed without repeating its proof; the
same marked φ and own cyclic lines are preserved. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open HigherReconstruction.OriginalFiniteTorPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
set_option synthInstance.maxHeartbeats 200000 in
def originalFixedPhiLiteralNativeGammaFullDual53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torA : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torB : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (cos : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      originalCOS35At43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :=
  letI := A.active
  letI := B.active
  let FA := originalPeifferLHFibre51 ((C R M).data k) lh
  let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
  let X := originalOrdinaryCentralK53 A aAR aLD FA
  let Y := originalOrdinaryCentralK53 B bAR bLD FB
  (originalFixedPhiLiteralFullDualFromLHSelectedTorCOS53 A B phi
    aAR aLD bAR bLD iwA iwB roots lh bcl torA torB cos).trans
      (original53NativeGammaLineConditionIff A B phi X Y)

#print axioms originalFixedPhiLiteralNativeGammaFullDual53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
