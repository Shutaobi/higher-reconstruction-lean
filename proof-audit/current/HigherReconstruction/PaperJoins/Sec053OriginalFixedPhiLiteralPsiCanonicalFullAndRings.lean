import HigherReconstruction.PaperJoins.Sec053OriginalLiteralFullDualSamePhiNativeCanonicalRings
import HigherReconstruction.PaperJoins.Sec053GenericNativeOriginalBoothSiteFromLiteralPsi
import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiLiteralNativeGammaFullDual

/-! Full original 5.3 fixed-phi reconstruction and whole singularity
consequence on arbitrary original E/R and E'/R'. The two actual Booth sites
are constructed from canonical native SY and their own strict quotient
ψ's. The hypothesis is now the actual native Γ_J full-dual HH³ line equality,
converted through the exact already verified same-Order square. Only the
exact enriched extension on each actual ψ and same-model
Booth statement remain (in NativeOriginalBoothLiteralRight53); no supplied Γ,
SES, unrelated singularity model, or arbitrary BoothSite premise. -/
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

open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch
variable [CharZero k] {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} k} {m : Morse k}
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic DiagonalDGA Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 200000 in
def originalFixedPhiLiteralPsiCanonicalFullAndRings53
    (phi : (C R M).A k ≃ₐ[k] (C R' N).A k)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torA : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torB : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (cos : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      originalCOS35At43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary)
    (rightA : NativeOriginalBoothLiteralRight53 A K)
    (rightB : NativeOriginalBoothLiteralRight53 B K)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : CW93PublishedFiniteStatement31 k R) (hCW' : CW93PublishedFiniteStatement31 k R')
    (hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen k) (nul : Moser.InverseLimit.AffineNullstellensatz k)
    (ex : Kadeishvili.{0,0} k) (crossing : Crossing.{0,0} k)
    (period : Hyperbolic.Periodicity k)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)) :=
  let sa := rightA.site E m hNamed hCW hStacks
  let sb := rightB.site E' m hNamed hCW' hStacks'
  let pa := rightA.siteNonpositive E m hNamed hCW hStacks
  let pb := rightB.siteNonpositive E' m hNamed hCW' hStacks'
  let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  letI := A.active
  letI := B.active
  let FA := originalPeifferLHFibre51 ((C R M).data k) lh
  let FB := originalPeifferLHFibre51 ((C R' N).data k) lh
  let X := originalOrdinaryCentralK53 A aAR aLD FA
  let Y := originalOrdinaryCentralK53 B bAR bLD FB
  let line := original53NativeGammaLineConditionIff A B phi X Y
  fun (unique : Uniqueness.{0,0} CF.L) (graph : Graph.COS41.{0,0} CF.L)
    (nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual) =>
    fun hK =>
      originalLiteralFullDualSamePhiNativeCanonicalRings53 A B phi
        aAR aLD bAR bLD iw lh bcl torA torB cos sa sb pa pb hNamed
        hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul ex crossing
        period takE takF unique graph nativeDR (line.mpr hK)

#print axioms originalFixedPhiLiteralPsiCanonicalFullAndRings53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
