import HigherReconstruction.PaperJoins.Sec085ActualHcHcPairWithPublishedArithmetic
import HigherReconstruction.PaperJoins.Sec085ActualWHcNativeCoreFromLiteralPsi

/-! The algebra-constancy half of the original Theorem 8.1, through exactly
the same native printed-source / ψ / actual W construction as the final
Corollary 8.5. No distinctness, contact, higher reconstruction, full
zigzag, COS envelope or target marking premise. -/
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
variable (Dc : N.base.ProperGDComparisons c i hi)

/-- A single prepared side on the exact direct printed KM source, with
the one actual literal Booth comparison. Seal this dependent construction
before pairing, so the original joint endpoint does not repeatedly
expand the old six-chart native geometry and whole marked models. -/
def actualPreparedLiteralHcOnDirectPrintedSource81
    (mov : OriginalZeroFibreMOVPolynomialRead85 K)
    (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
    (lh : Anchor.Local.LHInput K)
    (rightC : actualPaperPhysicalWitnessHcLiteralRightInput85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))) Kperf)
    (afterC : actualPaperPhysicalWitnessHcAfterCoreNamedLiterature85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))))
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
    (hCW : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
    (hStacks : NativeDepthSingletonExtendStacks090R31 (FormalDiagonalHessian.P K Formal.V))
    (takE : ActualCohOrdinarySupportInverseTakahashi51021 (R:=Local.BaseRing c) (Fintype.card Formal.V - 1)) :
    PreparedActualCor85Side85 (First.germ c) Kperf m := by
  let hilb := mov.hilbert
  let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))
  let coreC := actualPaperPhysicalWitnessHcNativeCoreFromLiteralPsi85 wc serre Kperf m rightC hNamed hCW hStacks takE
  let namedC := actualPaperPhysicalWitnessHcBoothFromNativeCoreAndLiterature85 wc serre Kperf m coreC afterC
  let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre (First.germ c) Kperf m namedC lh
  exact (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry c i hi Sc Dc.toRead)).actualPreparedCor85SideOfWitness81
    (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry c i hi Sc Dc.toRead)) N.base.O.Kar
    (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry c i hi Sc Dc.toRead))
    (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry c i hi Sc Dc.toRead)).2.2.2.2.2 wc hilb serre portsc

#print axioms actualPreparedLiteralHcOnDirectPrintedSource81
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
