import HigherReconstruction.PaperJoins.Sec085PreparedActualCor85Side
import HigherReconstruction.PaperJoins.Sec085ActualCommonZeroOwnLH
import HigherReconstruction.PaperJoins.Sec085ActualOrbitSourcesNoFullFromRingReconstruction

/-! The paper-level two-side terminal, factored through the two
already typed own physical-output packets. All ambient and central
module dictionaries are stored once per side. The actual orders,
actual Booth/Orlov sides and their canonical Quot(0) marks come from
the same data. Native DR proves none on precisely the two typed Fulls;
own LH choices and all ordinary markings are internal. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress PeifferLinear PeifferBridge TwoTerm
open Fibre.McKay IsLocalRing
open PeifferBar.Adjoined.Modifying
open PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive.COS.OriginalZeroIngress FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open ResidueDual.Node.Chart OneCurve.Four
open Characteristic.K Characteristic.K.HExt.Polar PrimeGrowth
open Characteristic.K.HExt Characteristic.K.HExt.Unary Characteristic.K.HExt.Unary.Monomial
open Characteristic.K.HExt.Unary.Monomial.Graph.Angular
open ContactDescent.Small ContactDescent.Small.Bridge
open OddRoof OddRoof.Taylor.Prism OddRoof.Taylor.Prism.LinearRoof
open LaurentRoof DiscChart.Weight PolyComparison ContactFormal.HKR.CF.Laurent.Angle
open PolyComparison.Flow OneWidth PointRecovery.Morita PointRecovery.Morita.Hoch
open BRTV BRTV.Fibre
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open SYStalk.OmegaCup31 Hyperbolic DiagonalDGA Axis.MatrixBar.FirstJet
open BRTV.Source.Raw
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] Series.isLocal Series.isNoetherian MarkedData.complete
universe z
set_option autoImplicit false
set_option maxRecDepth 12500
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type} [Field K] [CharZero K] {c d : K}
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable {Eq₀ : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Eq₁ : ResidueDual.Node.Chart.Equation K I' (Local.BaseRing d)}
variable (X : PreparedActualCor85Side85 Eq₀ Kperf m)
variable (Y : PreparedActualCor85Side85 Eq₁ Kperf m)

theorem originalActualCor85FromTwoPreparedOwnSides85
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (lh : Anchor.Local.LHInput K) (cosC : X.ownEnvelope)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
    (hCW : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
    (hCW' : CW93PublishedFiniteStatement31 K (Local.BaseRing d))
    (hStacks : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K I))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K I'))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} K,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} K,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} K)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} K)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} K)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      (Eq₀.orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen K)
    (nul : Moser.InverseLimit.AffineNullstellensatz K)
    (ex : Kadeishvili.{0,0} K) (crossing : Crossing.{0,0} K)
    (period : Hyperbolic.Periodicity K)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card I - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing d) (Fintype.card I' - 1))
    (ne : c ≠ d) :
    let CF := Classical.choice (cfCommonCoefficientField_exists31 K ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (Eq₀.split m).residual),
    actualCommonZeroOwnLHOutcome85 X.ownSide Y.ownSide X.result Y.result lh := by
  intro CF unique graph nativeDR
  letI := X.domainR
  letI := Y.domainR
  have cosTyped := actualClosedSideThreeEnvelope85 X.ownSide X.result
    (actualClosedOwnLHChoice85 (K:=K) (c:=c) (M:=X.M) lh) base (X.ownSideEnvelope cosC)
  have none := originalActualClosedFullsNoFullFromRingReconstruction85
    X.ownOrder Y.ownOrder X.ports.site Y.ports.site X.ports.nonpositive Y.ports.nonpositive
    hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7
    ch nul ex crossing period takE takF ne unique graph nativeDR
  exact originalActualCommonZeroOwnLHAllMarkings85 X.ownSide Y.ownSide X.result Y.result
    inj roots cb euler base X.classA Y.classA lh cosTyped none

#print axioms originalActualCor85FromTwoPreparedOwnSides85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
