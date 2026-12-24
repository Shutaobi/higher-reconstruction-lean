import HigherReconstruction.PaperJoins.Sec053OriginalFixedPhiLiteralFullDualFromLHSelectedTorCOS
import HigherReconstruction.PaperJoins.Sec053OriginalMCMSummandFromActualBooth646Input
import HigherReconstruction.PaperJoins.Sec053TwoBoothSitesFullPathOfZigzag
import HigherReconstruction.PaperJoins.Sec078OriginalTwoBoothModelsToTrueSYCanonicalFour
import HigherReconstruction.PaperJoins.Sec021OriginalFourConditionsWithNativeDRPiZero

/-! The exact full-dual fixed-phi classifier now gives the same marked
original full zigzag and the actual canonical whole and supported
singularity equivalences. The actual real CF weights and common scalar
field and native DR maps supply the ring endpoint: no caller-provided
old model classification, graph analytical package or Core.change. -/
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
def originalLiteralFullDualSamePhiNativeCanonicalRings53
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
    (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
    (pa : sa.Nonpositive 3) (pb : sb.Nonpositive 3)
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
  let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  fun (unique : Uniqueness.{0,0} CF.L) (graph : Graph.COS41.{0,0} CF.L)
      (nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual) =>
    let classifier := originalFixedPhiLiteralFullDualFromLHSelectedTorCOS53 A B phi
      aAR aLD bAR bLD (A.finite_length iw) (B.finite_length iw)
      (FiniteQuotient.Recognition.rootCondition nul) lh bcl torA torB cos
    fun hK =>
      show ∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
        (∀ x, fullH0 ((C R' N).data k) (z.equiv 0 x) =
          phi (fullH0 ((C R M).data k) x)) ∧
        Nonempty (_root_.HigherReconstruction.Periodic.Cat.Path sa.sg sb.sg) ∧
        Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
          (actualSYReferenceSingularity31 k (R:=R')).model) ∧
        Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).supported
          (actualSYReferenceSingularity31 k (R:=R')).supported) ∧
        Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') from by
        obtain ⟨z,hz⟩ := classifier.mpr hK
        obtain ⟨route⟩ := originalTwoBoothSitesFullPathOfZigzag53 A B sa sb
          (originalBooth646OnOriginalMCM53 A sa pa) (originalBooth646OnOriginalMCM53 B sb pb) z
        let q := OneCurve.Four.Models.originalBoothFullPathToCanonicalWhole78 sa.original sb.original route
          hNamed hCW hCW' hStacks hStacks'
        have hq : Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
          (actualSYReferenceSingularity31 k (R:=R')).model) := ⟨q⟩
        have all := originalFourConditionsViaActualNativeDRPiZero21
          E E' m hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
          h7 ch nul ex crossing period takE takF (@unique) (@graph) nativeDR
        have supp := all.2.2.2.1.mp hq
        have rings := all.2.2.2.2.2.1 supp 3
          (PrimeGrowth.Hypersurface.three_chains.mpr A.dim)
          (PrimeGrowth.Hypersurface.three_chains.mpr B.dim)
        exact ⟨z,hz,⟨route⟩,hq,supp,rings.2.1,rings.2.2⟩

#print axioms originalLiteralFullDualSamePhiNativeCanonicalRings53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
