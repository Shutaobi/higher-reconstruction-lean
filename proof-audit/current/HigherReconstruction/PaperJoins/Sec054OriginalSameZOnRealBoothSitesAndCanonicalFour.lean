import HigherReconstruction.PaperJoins.Sec054OriginalFiniteSameFixedZigzagForAllActualGeomComparisons
import HigherReconstruction.PaperJoins.Sec078OriginalTwoBoothModelsToTrueSYCanonicalFour

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four FixedPhi.Ordinary

variable {k R M : Type} [Field k] [CharZero k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M]
    [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {E : Equation k I R} {E' : Equation k J R'} {K : Cat.Perfect.{0,1} k} {m : Morse k}
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic
open DiagonalDGA PointRecovery.Morita PointRecovery.Morita.Hoch
open Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison PolyComparison.Flow
open ContactFormal.HKR.CF.Laurent.Angle Motion Motion.Stokes Motion.Stokes.Configuration
open ResidueDual.Node.Chart.OneWidth
open Motion Motion.Stokes Motion.Stokes.Configuration
variable {h : Type} [Field h] [CharZero h]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 230000 in
/-- One fixed-original-mark z is chosen before *either* geometric site.
For every two later actual Booth sites, use canonical Theorem 2.1
on the unmarked full route of that very z. No old support classification
or normalized-chart presentation is needed as an independent premise. -/
theorem originalFiniteFixedZigzagThenCanonicalFour54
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
        (_ha : ∀ i : ℤ, i ≤ 0 →
          Function.Bijective ((sa.src.f.thenMap (sa.arrow.endMap sa.Q)).onH i))
        (_hb : ∀ i : ℤ, i ≤ 0 →
          Function.Bijective ((sb.src.f.thenMap (sb.arrow.endMap sb.Q)).onH i))
    (_hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (_hCW : CW93PublishedFiniteStatement31 k R) (_hCW' : CW93PublishedFiniteStatement31 k R')
    (_hStacks : NativeDepthSingletonExtendStacks090R31 (P k I))
    (_hStacks' : NativeDepthSingletonExtendStacks090R31 (P k J))
    (_Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (_Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (_Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (_Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (_Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k)
    (_scalar : ℝ →+* h)
    (_h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (E.orderA5 m))
    (_D : ResidueDual.Node.Chart.Core (k':=h) k)
    (_ch : Moser.AffineZariski.ChevalleyOpen k)
    (_nul : Moser.InverseLimit.AffineNullstellensatz k)
    (_cos : Graph.COS41.{0,0} h)
    (_dr : (E.split m).o.isSome = true → DRComponentInput h (E.split m).residual)
    (_dr' : DR22 ((E.split m).normalized.ordered h) (fixedLabels (E.split m).residual)
      (width (E.split m).residual))
    (_period : Hyperbolic.Periodicity k)
    (_takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R) (Fintype.card I - 1))
    (_takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=R') (Fintype.card J - 1)),
    Nonempty (OnPerfect (actualSYReferenceSingularity31 k (R:=R)).model
      (actualSYReferenceSingularity31 k (R:=R')).model) ∧
    Characteristic.K.HExt.Polar.Contact E.F E'.F ∧ Nonempty (R ≃ₐ[k] R') := by
  obtain ⟨z,hz,_⟩ := originalFiniteFixedZigzagThenActualContact54
    (E:=E) (E':=E') (K:=K) (m:=m) (kw:=h) (Zf:=ℝ)
    A B γR φcon γU hf aAR aLD bAR bLD iw roots lh bcl torR torU lit
  refine ⟨z,hz,?_⟩
  intro sa sb ha hb hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
    scalar h7 D ch nul cos dr dr' period takE takF
  exact originalRingsOfTwoActualBoothSitesViaCanonicalFour78
    A B sa sb ha hb z hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect
      scalar h7 D ch nul cos dr dr' period takE takF

#print axioms originalFiniteFixedZigzagThenCanonicalFour54
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
