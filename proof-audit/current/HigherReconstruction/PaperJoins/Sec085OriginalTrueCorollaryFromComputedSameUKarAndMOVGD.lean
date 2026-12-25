import HigherReconstruction.PaperJoins.Sec085OriginalTrueCorollaryNamedInitialKellerFromMOVAndNamedDerivedGD
import HigherReconstruction.PaperJoins.Sec081ActualComputedNormalizedKarSameUSource
import HigherReconstruction.PaperJoins.Sec081ActualComputedWeylMarkingReduction

/-! The original complex-field result at the computed D5/Kar normalization.
The common source is assembled from the independent named basic bundle
on that chosen normalized marked source, exact scalar comparison,
actual local freeness and genuine derived reads. All subsequent central
and GD data literally refer to this common same-U source. No free
NativeDirectPrintedKMCommonRead or alternate old End presentation is
an input. The actual named MOV and derived GD consumers are unchanged. The
same native linear lift supplies its residual short-arm diagram
marking and invariance on the literal quotient, independently of the
universal arbitrary-common-target conclusion below. -/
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
open Periodic.Cat Periodic.Cat.DG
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
universe v w v' w' z
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

attribute [local instance] First.four HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.central_local

attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
open scoped BigOperators

local notation "K" => ℂ
variable {c d i : ℂ} {hi : i ^ 2 = -1}
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 K))
variable {marking : NativeActualPrintedKMLinearComparison81}
variable (karSource : NativeKarNamedBasicOnComputedNormalizedSource81 marking)
variable (derivedSource : NativeKarNamedBasicOnComputedNormalizedSource81.NamedRegularDerivedRealization.{v,w,v',w',z} karSource)
variable (remaining : NativeCommonReadsOverFixedPrintedKar81 (karSource.toPrintedSource derivedSource))

theorem originalCorollary85FromActualNormalizedSameUAndMOVAndNamedDerivedGD :
    let N :=
      actualCommonReadFromComputedNormalizedKar81 karSource derivedSource remaining
    ∀ (Sc : N.base.CentralRead c i hi)
      (Sd : N.base.CentralRead d i hi)
      (old : NativeOriginalKMRationalResidueRead81 K)
      (topC : NativeOriginalKMArcTopRead81 c i hi old)
      (topD : NativeOriginalKMArcTopRead81 d i hi old)
      (gdC : NativeOriginalKMCrepancyGDRead81.{0,v,w} c i hi old topC)
      (gdD : NativeOriginalKMCrepancyGDRead81.{0,v,w} d i hi old topD)
      (transportC : NativeOriginalCompletedNativeGDTransport81 gdC)
      (transportD : NativeOriginalCompletedNativeGDTransport81 gdD)
      (top0 : NativeOriginalKMZeroTopRead81 old)
      (centralC : NativeOriginalKMCentralGDRead81 N.base Sc old top0)
      (centralD : NativeOriginalKMCentralGDRead81 N.base Sd old top0)
      (namedC : NativeOriginal81ProperGDNamedDerivedInputs N.base Sc gdC transportC centralC)
      (namedD : NativeOriginal81ProperGDNamedDerivedInputs N.base Sd gdD transportD centralD)
      (movFormula : actualZeroFibreMOVPublishedFormula85 K)
      (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
      (lh : Anchor.Local.LHInput K)
      (pub : PublishedPhysicalDGUniversal85 K)
      (fib : NativeKellerPhysicalFibrancyRead85 K frame)
      (rightC : actualPaperPhysicalWitnessHcKellerRightData85
        (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))) serre Kperf frame)
      (afterC : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
        (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))))
      (rightD : actualPaperPhysicalWitnessHcKellerRightData85
        (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))) serre Kperf frame)
      (afterD : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
        (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))))
      (_cosNamedC : actualPaperPhysicalWitnessPublishedCOS35Input85
        (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))) serre lh)
      {F : Type} [Field F] [Algebra (Base K) F]
      (_inj : Function.Injective (algebraMap (Base K) F)) (_roots : Block.RootCondition F)
      (_cb : CB F) (_euler : Simples.CBKCompare.EulerFromPresentation F) (_base : Block.RootCondition K)
      (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
      (hCW : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
      (hCW' : CW93PublishedFiniteStatement31 K (Local.BaseRing d))
      (hStacks : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
      (hStacks' : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
      (_Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} K,
        PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
      (_Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} K,
        PointRecovery.Morita.Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
      (_Ks : OrdinaryKellerGraphLaw31.{0,0,0} K)
      (_Kl : OrdinaryKellerGraphLaw31.{0,0,1} K)
      (_Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} K)
      (_h7 : _root_.HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.Cross.Matrix.Intrinsic.PublishedRealCFEquation7_31
        ((First.germ c).orderA5 m))
      (_ch : Moser.AffineZariski.ChevalleyOpen K)
      (_nul : Moser.InverseLimit.AffineNullstellensatz K)
      (_ex : Kadeishvili.{0,0} K) (_crossing : Crossing.{0,0} K)
      (_period : Hyperbolic.Periodicity K)
      (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card Formal.V - 1))
      (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing d) (Fintype.card Formal.V - 1))
      (_ne : c ≠ d),
    let mov := actualZeroFibreMOVFromPublishedFormula85 K movFormula
    let K₀ := Kperf.selectInitialSourceRawFlags85
    let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))
    let wd := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))
    let rC := actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85 wc serre Kperf frame
      rightC hNamed hCW hStacks pub fib
    let rD := actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85 wd serre Kperf frame
      rightD hNamed hCW' hStacks' pub fib
    let X := actualPreparedLiteralHcOnDirectPrintedSource81 (Kperf:=K₀) (m:=m) N Sc ((namedC.toExactInputs).toComparisons) mov serre lh
      rC afterC hNamed hCW hStacks takE
    let Y := actualPreparedLiteralHcOnDirectPrintedSource81 (Kperf:=K₀) (m:=m) N Sd ((namedD.toExactInputs).toComparisons) mov serre lh
      rD afterD hNamed hCW' hStacks' takF
    let CF := Classical.choice (cfCommonCoefficientField_exists31 K ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    marking.HasResidualDiagramMarking81 ∧
    ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L ((First.germ c).split m).residual),
      originalFixedCoordinateAllOrdinaryTargetsOutcome85 X Y lh := by
  intro N Sc Sd old topC topD gdC gdD transportC transportD top0 centralC centralD namedC namedD movFormula serre lh pub fib rightC afterC rightD afterD cosNamedC F instF instAlg inj roots cb euler base hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul ex crossing period takE takF ne
  exact ⟨marking.actualResidualDiagramMarkingCertificate81,
  originalCorollary85ExactNamedInitialKellerFromMOVAndNamedDerivedGD (Kperf:=Kperf) (m:=m)
    frame N Sc Sd old topC topD gdC gdD transportC transportD top0 centralC centralD namedC namedD
    movFormula serre lh pub fib rightC afterC rightD afterD cosNamedC inj roots cb euler base
    hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7 ch nul ex crossing period takE takF ne⟩

#print axioms originalCorollary85FromActualNormalizedSameUAndMOVAndNamedDerivedGD
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
