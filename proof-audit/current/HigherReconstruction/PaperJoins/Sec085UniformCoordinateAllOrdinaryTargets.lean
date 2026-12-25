import HigherReconstruction.PaperJoins.Sec085ActualCor85FromSameOriginalNamedGeometry
import HigherReconstruction.PaperJoins.Sec085ActualCor85TwoPreparedOwnSides
import HigherReconstruction.PaperJoins.Sec085ActualWholePackageCor85
/-! Choose one coordinate θ from the common zero quotient before any side marking.
The coefficient package on R is internally transported along this fixed θ; it does
not change when either α, δ, or the pair of curve parameters varies. -/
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
variable {K : Type} [Field K] [CharZero K] {c d : K}
variable {I I' : Type} [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
variable {Kperf : _root_.HigherReconstruction.Periodic.Cat.Perfect.{0,1} K}
variable {m : ResidueDual.Node.Chart.Morse K}
variable {Eq₀ : ResidueDual.Node.Chart.Equation K I (Local.BaseRing c)}
variable {Eq₁ : ResidueDual.Node.Chart.Equation K I' (Local.BaseRing d)}
variable (X : PreparedActualCor85Side85 Eq₀ Kperf m)
variable (Y : PreparedActualCor85Side85 Eq₁ Kperf m)

def originalFixedCoordinateAllOrdinaryTargetsOutcome85 (lh : Anchor.Local.LHInput K) : Prop :=
  let u₁ := actualClosedOwnLHChoice85 (K:=K) (c:=c) (M:=X.M) lh
  let u₂ := actualClosedOwnLHChoice85 (K:=K) (c:=d) (M:=Y.M) lh
  ∀ (R : Type) [Ring R] [Algebra K R] (θ : Quot (0:K) ≃ₐ[K] R)
    (α : (actualClosedOrbitSource85 X.ownSide X.result u₁).Ordinary ≃ₐ[K] R)
    (δ : (actualClosedOrbitSource85 Y.ownSide Y.result u₂).Ordinary ≃ₐ[K] R),
    let J := (actualCommonZeroDiskPack85 (K:=K)).relabel θ
    actualCor85WholePackageOutcome85 X.ownSide Y.ownSide X.result Y.result u₁ u₂ J α δ lh

theorem originalFixedCoordinateAllOrdinaryTargetsFromCanonical85
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
    (lh : Anchor.Local.LHInput K) (cos : X.ownEnvelope)
    (can : actualCommonZeroOwnLHOutcome85 X.ownSide Y.ownSide X.result Y.result lh) :
    originalFixedCoordinateAllOrdinaryTargetsOutcome85 X Y lh := by
  letI := X.domainR
  letI := Y.domainR
  let u₁ := actualClosedOwnLHChoice85 (K:=K) (c:=c) (M:=X.M) lh
  let u₂ := actualClosedOwnLHChoice85 (K:=K) (c:=d) (M:=Y.M) lh
  have noFull : IsEmpty (COS.Zigzag (actualClosedOrbitSource85 X.ownSide X.result u₁).Full
      (actualClosedOrbitSource85 Y.ownSide Y.result u₂).Full) := can.2.2.2.2
  have cosTyped := actualClosedSideThreeEnvelope85 X.ownSide X.result u₁ base
    (X.ownSideEnvelope cos)
  intro R _ _ θ α δ
  exact originalHcDirectActualClosedSidesAllPackageMarkings85 X.ownSide Y.ownSide
    X.result Y.result u₁ u₂ inj roots cb euler base X.classA Y.classA cosTyped noFull
    ((actualCommonZeroDiskPack85 (K:=K)).relabel θ) α δ lh

#print axioms originalFixedCoordinateAllOrdinaryTargetsFromCanonical85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
