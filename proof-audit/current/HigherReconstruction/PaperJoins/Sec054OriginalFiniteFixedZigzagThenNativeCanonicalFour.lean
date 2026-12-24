import HigherReconstruction.PaperJoins.Sec054OriginalFiniteSameFixedZigzagForAllActualGeomComparisons
import HigherReconstruction.PaperJoins.Sec053OriginalLiteralFullDualSamePhiNativeCanonicalRings

/-! The original finite fixed-mark lift is chosen before either Booth site.
The same z now reaches the actual canonical whole and ring endpoint
via the actual common CF field and native DR maps. No geometric
contraction hypothesis, arbitrary scalar/Core or old local DR ports. -/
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

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4500000 in
set_option synthInstance.maxHeartbeats 230000 in
theorem originalFiniteFixedZigzagThenNativeCanonicalFour54
    {D D' : Type} [Ring D] [Ring D'] [Algebra k D] [Algebra k D']
    (γR : D ≃ₐ[k] Stable R M) (φcon : D ≃ₐ[k] D') (γU : D' ≃ₐ[k] Stable R' N)
    (hf : Module.Finite k D)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (torR : letI := A.active
      actualTorReadAtFibre53 A (originalPeifferLHFibre51 ((C R M).data k) lh))
    (torU : letI := B.active
      actualTorReadAtFibre53 B (originalPeifferLHFibre51 ((C R' N).data k) lh))
    (lit : letI := A.active
      let F := originalPeifferLHFibre51 ((C R M).data k) lh
      OneObjectSourceSlot.LiteratureAtThePoint53
        (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    ∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      (∀ x, γU.symm ((actual (T:=R') (M:=N) k).symm
        (fullH0 ((C R' N).data k) (z.equiv 0 x))) =
          φcon (γR.symm ((actual (T:=R) (M:=M) k).symm
            (fullH0 ((C R M).data k) x)))) ∧
      ∀ (sa : BoothSite E M K m) (sb : BoothSite E' N K m)
        (_pa : sa.Nonpositive 3) (_pb : sb.Nonpositive 3)
        (_hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
        (_hCW : CW93PublishedFiniteStatement31 k R) (_hCW' : CW93PublishedFiniteStatement31 k R')
        (_hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
        (_hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
        (_Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
          PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
        (_Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
          PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
        (_Ks : OrdinaryKellerGraphLaw31.{0,0,0} k)
        (_Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
        (_Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
        (_h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
          (E.orderA5 m))
        (_ch : Moser.AffineZariski.ChevalleyOpen k)
        (_nul : Moser.InverseLimit.AffineNullstellensatz k)
        (_ex : Kadeishvili.{0,0} k) (_crossing : Crossing.{0,0} k)
        (_period : Hyperbolic.Periodicity k)
        (_takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
        (_takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)),
        let CF := Classical.choice (cfCommonCoefficientField_exists31 k ℝ)
        letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
        ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
          (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (E.split m).residual),
          Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
            (actualSYReferenceSingularity31 k (R:=R')).model) ∧
          Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  obtain ⟨z,hz,_⟩ := originalFiniteFixedZigzagThenActualContact54
    (E:=E) (E':=E') (K:=K) (m:=m) (kw:=k) (Zf:=ℝ)
    A B γR φcon γU hf aAR aLD bAR bLD iw roots lh bcl torR torU lit
  refine ⟨z,hz,?_⟩
  intro sa sb pa pb hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
    h7 ch nul ex crossing period takE takF CF unique graph nativeDR
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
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
  exact ⟨hq,rings.2.1,rings.2.2⟩

#print axioms originalFiniteFixedZigzagThenNativeCanonicalFour54
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
