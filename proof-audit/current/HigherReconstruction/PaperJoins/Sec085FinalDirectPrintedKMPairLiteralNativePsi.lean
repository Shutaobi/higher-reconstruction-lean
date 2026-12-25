import HigherReconstruction.PaperJoins.Sec085ActualHcHcPairWithPublishedArithmetic
import HigherReconstruction.PaperJoins.Sec085ActualWHcNativeCoreFromLiteralPsi
import HigherReconstruction.PaperJoins.Sec085OuterUniformCoordinateAllOrdinaryTargets

/-! The direct printed-KM source and its same physical supports are now
consumed via the actual canonical native SY world and actual strict
column ψ. Only one enriched per(Q) extension contract per side, its
published nonpositive theorem, and the independent cited continuation
remain; no raw Booth site, Gamma, regular/naturality, classification,
or a second Orlov model appears as a premise. The two sides are the
actual H_c/H_d and the conclusion is the uniform-coordinate all-markings
form of Corollary 8.5. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open HROriginalKMSixCompletedContraction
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
universe v w
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] First.four HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.central_local

attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
open scoped BigOperators

variable {K : Type} [Field K] [CharZero K] {c d i : K} {hi : i ^ 2 = -1}
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable (N : NativeDirectPrintedKMCommonRead81.{0,v,w} (K:=K))
variable (Sc : N.base.CentralRead c i hi)
  (Dc : N.base.ProperGDComparisons c i hi)
variable (Sd : N.base.CentralRead d i hi)
  (Dd : N.base.ProperGDComparisons d i hi)

theorem actualHcHcPairFromDirectPrintedKMAndLiteralPsi85
    (mov : OriginalZeroFibreMOVPolynomialRead85 K)
    (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
    (lh : Anchor.Local.LHInput K)
    (rightC : actualPaperPhysicalWitnessHcLiteralRightInput85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))) Kperf)
    (afterC : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))))
    (rightD : actualPaperPhysicalWitnessHcLiteralRightInput85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))) Kperf)
    (afterD : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))))
    (cosNamedC : actualPaperPhysicalWitnessPublishedCOS35Input85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))) serre lh)
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : Simples.CBKCompare.EulerFromPresentation F) (base : Block.RootCondition K)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
    (hCW : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
    (hCW' : CW93PublishedFiniteStatement31 K (Local.BaseRing d))
    (hStacks : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} K,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} K,
      PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} K)
    (Kl : OrdinaryKellerGraphLaw31.{0,0,1} K)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} K)
    (h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
      ((First.germ c).orderA5 m))
    (ch : Moser.AffineZariski.ChevalleyOpen K)
    (nul : Moser.InverseLimit.AffineNullstellensatz K)
    (ex : Kadeishvili.{0,0} K) (crossing : Crossing.{0,0} K)
    (period : Hyperbolic.Periodicity K)
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card Formal.V - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing d) (Fintype.card Formal.V - 1))
    (ne : c ≠ d) :
    let hilb := mov.hilbert
    let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))
    let wd := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))
    let coreC := actualPaperPhysicalWitnessHcNativeCoreFromLiteralPsi85 wc serre Kperf m rightC hNamed hCW hStacks takE
    let namedC := actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85 wc serre Kperf m coreC afterC
    let coreD := actualPaperPhysicalWitnessHcNativeCoreFromLiteralPsi85 wd serre Kperf m rightD hNamed hCW' hStacks' takF
    let namedD := actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85 wd serre Kperf m coreD afterD
    let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre (First.germ c) Kperf m namedC lh
    let portsd := actualPaperPhysicalWitnessCanonicalPorts85 wd serre (First.germ d) Kperf m namedD lh
    let X := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry c i hi Sc Dc.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry c i hi Sc Dc.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry c i hi Sc Dc.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry c i hi Sc Dc.toRead)).2.2.2.2.2 wc hilb serre portsc
    let Y := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry d i hi Sd Dd.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry d i hi Sd Dd.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry d i hi Sd Dd.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry d i hi Sd Dd.toRead)).2.2.2.2.2 wd hilb serre portsd
    let CF := Classical.choice (cfCommonCoefficientField_exists31 K ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L ((First.germ c).split m).residual),
      originalFixedCoordinateAllOrdinaryTargetsOutcome85 X Y lh := by
  let wc := Classical.choice (NativeOwnUCentralGDInputsForCor85.ownWitness
    (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar)
  let wd := Classical.choice (NativeOwnUCentralGDInputsForCor85.ownWitness
    (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar)
  let coreC := actualPaperPhysicalWitnessHcNativeCoreFromLiteralPsi85 wc serre Kperf m rightC hNamed hCW hStacks takE
  let coreD := actualPaperPhysicalWitnessHcNativeCoreFromLiteralPsi85 wd serre Kperf m rightD hNamed hCW' hStacks' takF
  let namedC := actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85 wc serre Kperf m coreC afterC
  let namedD := actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85 wd serre Kperf m coreD afterD
  exact originalActualCor85ForFixedCoordinateOnAnyOrdinaryTarget85
    (Eq₀:=First.germ c) (Eq₁:=First.germ d) N.base Sc Dc Sd Dd
    mov.hilbert serre lh namedC namedD cosNamedC inj roots cb
    (Simples.CBKCompare.CBK_of_presentation F euler) base hNamed hCW hCW'
    hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul ex crossing period takE takF ne

#print axioms actualHcHcPairFromDirectPrintedKMAndLiteralPsi85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
