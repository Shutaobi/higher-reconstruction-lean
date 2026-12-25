import HigherReconstruction.PaperJoins.Sec085OriginalHcHcPairFromDirectPrintedKMSource
import HigherReconstruction.PaperJoins.Sec085ActualClosedSidesGradedBoothPair
import HigherReconstruction.PaperJoins.Sec085ActualOrbitCanonicalMarkToZero
import HigherReconstruction.PaperJoins.Sec085ActualCommonZeroOwnLH

/-! Separate the constant ordinary and periodic graded assertions of
Theorem 8.1 from the distinct-parameter orbit assertion of Corollary 8.5.
There is no c ≠ d premise, no common target marking, no COS no-full
premise and no reconstruction/contact hypothesis here. The exact marks
and original derived quotients are the two same-W prepared sides. -/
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

variable {K : Type} [Field K] [CharZero K] {c d : K}
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable (X : PreparedActualCor85Side85 (First.germ c) Kperf m)
variable (Y : PreparedActualCor85Side85 (First.germ d) Kperf m)

/-- Use the *already typed* actual physical OrbitSource only as a
carrier of its ordinary algebra instances. The balanced LH choice is
already part of the prepared side's construction, and does not add a
new hypothesis to either outer theorem. Its Ordinary is definitionally
the original full quotient's H0, as proved by actualClosedOrbitSourceOrdinary85. -/
def actual81PreparedOrdinarySource85 {e : K}
    (Z : PreparedActualCor85Side85 (First.germ e) Kperf m)
    (lh : Anchor.Local.LHInput K) : First.ActualOrbitSource85 K := by
  letI := Z.domainR
  let u := actualClosedOwnLHChoice85 (K:=K) (c:=e) (M:=Z.M) lh
  exact actualClosedOrbitSource85 Z.ownSide Z.result u

def actual81PreparedCanonicalOrdinaryMark85 {e : K}
    (Z : PreparedActualCor85Side85 (First.germ e) Kperf m)
    (lh : Anchor.Local.LHInput K) :
    (actual81PreparedOrdinarySource85 Z lh).Ordinary ≃ₐ[K] Quot (0:K) := by
  letI := Z.domainR
  let u := actualClosedOwnLHChoice85 (K:=K) (c:=e) (M:=Z.M) lh
  exact actualClosedOrbitCanonicalMarkToZero85 Z.ownSide Z.result u

def actual81OrdinaryPairFromPreparedSides (lh : Anchor.Local.LHInput K) :
    (actual81PreparedOrdinarySource85 X lh).Ordinary ≃ₐ[K]
      (actual81PreparedOrdinarySource85 Y lh).Ordinary :=
  (actual81PreparedCanonicalOrdinaryMark85 X lh).trans
    (actual81PreparedCanonicalOrdinaryMark85 Y lh).symm

def actual81AlgebraPairOutcomeForAllParameters (lh : Anchor.Local.LHInput K) : Prop :=
  Nonempty ((actual81PreparedOrdinarySource85 X lh).Ordinary ≃ₐ[K]
      (actual81PreparedOrdinarySource85 Y lh).Ordinary) ∧
    PeriodFold.OwnGradedSide85.pairOutcome85
      (actualClosedGradedSide85 X.ownSide) (actualClosedGradedSide85 Y.ownSide)
      (compare c d).iso

theorem actual81ConstantAlgebrasFromTwoPreparedSides
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (lh : Anchor.Local.LHInput K) :
    actual81AlgebraPairOutcomeForAllParameters X Y lh := by
  letI := X.domainR
  letI := Y.domainR
  exact ⟨⟨actual81OrdinaryPairFromPreparedSides X Y lh⟩,
    originalActualClosedSidesGradedPair85 X.ownSide Y.ownSide X.result Y.result
      inj roots cb euler base X.classA Y.classA⟩

#print axioms actual81PreparedOrdinarySource85
#print axioms actual81PreparedCanonicalOrdinaryMark85
#print axioms actual81OrdinaryPairFromPreparedSides
#print axioms actual81ConstantAlgebrasFromTwoPreparedSides
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end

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
variable {K : Type} [Field K] [CharZero K] {c d i : K} {hi : i ^ 2 = -1}
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable (N : NativeDirectPrintedKMCommonRead81.{0,v,w} (K:=K))
variable (Sc : N.base.CentralRead c i hi)
  (Dc : N.base.ProperGDComparisons c i hi)
variable (Sd : N.base.CentralRead d i hi)
  (Dd : N.base.ProperGDComparisons d i hi)

theorem actual81ConstantAlgebrasFromDirectPrintedSourceForAllParameters
    (hilb : MOV.Hilbert
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
    (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
    (lh : Anchor.Local.LHInput K)
    (lowerC : actualPaperPhysicalWitnessHcStrictLowerChoices85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))) serre Kperf m)
    (lowerD : actualPaperPhysicalWitnessHcStrictLowerChoices85
      (Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))) serre Kperf m)
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K) :
    let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))
    let wd := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))
    let namedC := actualPaperPhysicalWitnessHcBoothFromRaw85 wc serre Kperf m lowerC
    let namedD := actualPaperPhysicalWitnessHcBoothFromRaw85 wd serre Kperf m lowerD
    let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre (First.germ c) Kperf m namedC lh
    let portsd := actualPaperPhysicalWitnessCanonicalPorts85 wd serre (First.germ d) Kperf m namedD lh
    let X := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry c i hi Sc Dc.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry c i hi Sc Dc.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry c i hi Sc Dc.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry c i hi Sc Dc.toRead)).2.2.2.2.2 wc hilb serre portsc
    let Y := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry d i hi Sd Dd.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry d i hi Sd Dd.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry d i hi Sd Dd.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry d i hi Sd Dd.toRead)).2.2.2.2.2 wd hilb serre portsd
    actual81AlgebraPairOutcomeForAllParameters X Y lh := by
  let wc := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry c i hi Sc Dc.toRead) N.base.O.Kar))
  let wd := Classical.choice ((NativeOwnUCentralGDInputsForCor85.ownWitness (G:=N.base.geometry d i hi Sd Dd.toRead) N.base.O.Kar))
  let namedC := actualPaperPhysicalWitnessHcBoothFromRaw85 wc serre Kperf m lowerC
  let namedD := actualPaperPhysicalWitnessHcBoothFromRaw85 wd serre Kperf m lowerD
  let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre (First.germ c) Kperf m namedC lh
  let portsd := actualPaperPhysicalWitnessCanonicalPorts85 wd serre (First.germ d) Kperf m namedD lh
  let X := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry c i hi Sc Dc.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry c i hi Sc Dc.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry c i hi Sc Dc.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry c i hi Sc Dc.toRead)).2.2.2.2.2 wc hilb serre portsc
  let Y := (NativeOwnUCentralGDInputsForCor85.ownP (G:=N.base.geometry d i hi Sd Dd.toRead)).actualPreparedCor85SideOfWitness81 (NativeOwnUCentralGDInputsForCor85.ownHC (G:=N.base.geometry d i hi Sd Dd.toRead)) N.base.O.Kar (NativeOwnUCentralGDInputsForCor85.ownD (G:=N.base.geometry d i hi Sd Dd.toRead)) (NativeOwnUCentralGDInputsForCor85.ownFrames (G:=N.base.geometry d i hi Sd Dd.toRead)).2.2.2.2.2 wd hilb serre portsd
  exact actual81ConstantAlgebrasFromTwoPreparedSides X Y inj roots cb euler base lh

#print axioms actual81ConstantAlgebrasFromDirectPrintedSourceForAllParameters
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
