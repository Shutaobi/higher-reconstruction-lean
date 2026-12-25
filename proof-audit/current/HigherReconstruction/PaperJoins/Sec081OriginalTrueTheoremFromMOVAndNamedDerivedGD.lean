import HigherReconstruction.PaperJoins.Sec081OriginalTrueTheoremNamedInitialKellerSameGD
import HigherReconstruction.PaperJoins.Sec085ActualZeroFibreMOVFromPublishedFormula
import HigherReconstruction.PaperJoins.Sec081ActualNativeNamedDerivedSameCompletedCentralInputsAdapter

/-! Original §8.1, on the same two physical witnesses, with the
ordinary zero-fibre MOV homogeneous pieces constructed from the named
published formula and the proper-GD comparisons constructed from the
independent standard affine-derived, perfect-dual and actual signed
Čech model reads. No prior combined comparison is a premise. -/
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
open HROriginalKMGenericGeometry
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
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 K))
variable (N : NativeDirectPrintedKMCommonRead81.{0,v,w} (K:=K))
variable (Sc : N.base.CentralRead c i hi)
variable (Sd : N.base.CentralRead d i hi)
variable (old : NativeOriginalKMRationalResidueRead81 K)
variable (topC : NativeOriginalKMArcTopRead81 c i hi old)
variable (topD : NativeOriginalKMArcTopRead81 d i hi old)
variable (gdC : NativeOriginalKMCrepancyGDRead81.{0,v,w} c i hi old topC)
variable (gdD : NativeOriginalKMCrepancyGDRead81.{0,v,w} d i hi old topD)
variable (transportC : NativeOriginalCompletedNativeGDTransport81 gdC)
variable (transportD : NativeOriginalCompletedNativeGDTransport81 gdD)
variable (top0 : NativeOriginalKMZeroTopRead81 old)
variable (centralC : NativeOriginalKMCentralGDRead81 N.base Sc old top0)
variable (centralD : NativeOriginalKMCentralGDRead81 N.base Sd old top0)
variable (namedC : NativeOriginal81ProperGDNamedDerivedInputs N.base Sc gdC transportC centralC)
variable (namedD : NativeOriginal81ProperGDNamedDerivedInputs N.base Sd gdD transportD centralD)

theorem originalTheorem81ExactNamedInitialKellerFromMOVAndNamedDerivedGD
    (movFormula : actualZeroFibreMOVPublishedFormula85 K)
    (g : Original81NamedElementaryGeometryInputs K)
    (s : Original81NamedActualSingularGeometryInputs K)
    (lh : Anchor.Local.LHInput K)
    (pub : PublishedPhysicalDGUniversal85 K)
    (fib : NativeKellerPhysicalFibrancyRead85 K frame)
    (rightC : actualPaperPhysicalWitnessHcKellerRightData85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))) g.serre Kperf frame)
    (afterC : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))))
    (rightD : actualPaperPhysicalWitnessHcKellerRightData85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))) g.serre Kperf frame)
    (afterD : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))))
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : Simples.CBKCompare.EulerFromPresentation F) (base : Block.RootCondition K)
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
    (hCW : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
    (hCW' : CW93PublishedFiniteStatement31 K (Local.BaseRing d))
    (hStacks : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
    (hStacks' : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card Formal.V - 1))
    (takF : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing d) (Fintype.card Formal.V - 1)) :
    let mov := actualZeroFibreMOVFromPublishedFormula85 K movFormula
    let K₀ := Kperf.selectInitialSourceRawFlags85
    let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc ((namedC.toExactInputs).toComparisons.toRead)) N.base.O.Kar))
    let wd := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd ((namedD.toExactInputs).toComparisons.toRead)) N.base.O.Kar))
    let rC := actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85 wc g.serre Kperf frame
      rightC hNamed hCW hStacks pub fib
    let rD := actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85 wd g.serre Kperf frame
      rightD hNamed hCW' hStacks' pub fib
    let X := actualPreparedLiteralHcOnDirectPrintedSource81 (Kperf:=K₀) (m:=m) N Sc ((namedC.toExactInputs).toComparisons) mov g.serre lh
      rC afterC hNamed hCW hStacks takE
    let Y := actualPreparedLiteralHcOnDirectPrintedSource81 (Kperf:=K₀) (m:=m) N Sd ((namedD.toExactInputs).toComparisons) mov g.serre lh
      rD afterD hNamed hCW' hStacks' takF
    ActualOriginal81CompletedGeometry gdC ∧
    ActualOriginal81CompletedGeometry gdD ∧
    actual81AlgebraPairOutcomeForAllParameters X Y lh ∧
    Jets22.Detection c d :=
  originalTheorem81ExactNamedInitialKellerSameGD (Kperf:=Kperf) (m:=m)
    frame N Sc Sd old topC topD gdC gdD transportC transportD top0 centralC centralD (namedC.toExactInputs) (namedD.toExactInputs)
    (actualZeroFibreMOVFromPublishedFormula85 K movFormula) g s lh pub fib rightC afterC rightD afterD inj roots cb euler base
    hNamed hCW hCW' hStacks hStacks' takE takF

#print axioms originalTheorem81ExactNamedInitialKellerFromMOVAndNamedDerivedGD
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
