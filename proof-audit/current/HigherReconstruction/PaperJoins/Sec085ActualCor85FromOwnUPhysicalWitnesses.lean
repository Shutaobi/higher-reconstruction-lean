import HigherReconstruction.PaperJoins.Sec085ActualCor85TwoPreparedOwnSides
import HigherReconstruction.PaperJoins.Sec081ActualPreparedCor85SideOfWitness
import HigherReconstruction.PaperJoins.Sec081ActualPaperPhysicalCor85WitnessFromOwnUAndActualCentralGD
import HigherReconstruction.PaperJoins.Sec085ActualPaperPhysicalWitnessNamedBoothPorts

/-! Final outer caller on the two original own-U physical witnesses.
The accepted own-U central-GD theorem supplies each Nonempty witness.
The remaining named Booth/Orlov and COS inputs are dependent on
those selected actual witnesses; the transfer is built internally
from the own LH fibre. Both prepared physical sides then use the
same original orders, marks, actual sites and central data. -/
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
variable {i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable (Kar : NativeActualOriginalKarMarkedChoice U)
variable {Tc : (publishedIndependentCompleted K c i hi).Modules}
variable {Td : (publishedIndependentCompleted K d i hi).Modules}
variable {V₀c Vtc : (publishedCompletedCentralSurface K c i hi).Modules}
variable {V₀d Vtd : (publishedCompletedCentralSurface K d i hi).Modules}
variable (Pc : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=Tc) (V₀:=V₀c) (Vt:=Vtc))
variable (Pd : NativeD5WholeCentralSameOriginalUnits K d i hi
  (U:=U) (U₀:=U₀) (T:=Td) (V₀:=V₀d) (Vt:=Vtd))
variable (hcc : Pc.oldToCompleted.IsCanonicalPullbackUnit)
variable (hcd : Pd.oldToCompleted.IsCanonicalPullbackUnit)
variable (Dc : NativeD5PublishedCompletedExactTraceInputs K c i hi Tc)
variable (Dd : NativeD5PublishedCompletedExactTraceInputs K d i hi Td)
variable (fc : ∀ a,NativeActualTPointwiseSplit Tc (nativeD5PublishedCompletedOrderedAtlas K c i hi a))
variable (fd : ∀ a,NativeActualTPointwiseSplit Td (nativeD5PublishedCompletedOrderedAtlas K d i hi a))

theorem originalActualCor85FromOwnUPhysicalWitnesses85
    (hilb : MOV.Hilbert
      (HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.arrows (0:K)))
    (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
    (lh : Anchor.Local.LHInput K)
    (physicalC : Nonempty
      (NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81 Pc hcc Kar Dc fc))
    (physicalD : Nonempty
      (NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81 Pd hcd Kar Dd fd))
    (namedC : actualPaperPhysicalWitnessExternalBoothPorts85
      (Classical.choice physicalC) serre Eq₀ Kperf m)
    (namedD : actualPaperPhysicalWitnessExternalBoothPorts85
      (Classical.choice physicalD) serre Eq₁ Kperf m)
    (cosNamedC : actualPaperPhysicalWitnessCOS35Inputs85
      (Classical.choice physicalC) serre lh)
    {F : Type} [Field F] [Algebra (Base K) F]
    (inj : Function.Injective (algebraMap (Base K) F)) (roots : Block.RootCondition F)
    (cb : CB F) (euler : CBK F) (base : Block.RootCondition K)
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
    let wc := Classical.choice physicalC
    let wd := Classical.choice physicalD
    let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre Eq₀ Kperf m namedC lh
    let portsd := actualPaperPhysicalWitnessCanonicalPorts85 wd serre Eq₁ Kperf m namedD lh
    let X := Pc.actualPreparedCor85SideOfWitness81 hcc Kar Dc fc wc hilb serre portsc
    let Y := Pd.actualPreparedCor85SideOfWitness81 hcd Kar Dd fd wd hilb serre portsd
    let CF := Classical.choice (cfCommonCoefficientField_exists31 K ℝ)
    letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
    ∀ (_unique : Uniqueness.{0,0} CF.L) (_graph : Graph.COS41.{0,0} CF.L)
      (_nativeDR : ActualNativeDRPiZeroInput31 CF.L (Eq₀.split m).residual),
      actualCommonZeroOwnLHOutcome85 X.ownSide Y.ownSide X.result Y.result lh :=
  let wc := Classical.choice physicalC
  let wd := Classical.choice physicalD
  let portsc := actualPaperPhysicalWitnessCanonicalPorts85 wc serre Eq₀ Kperf m namedC lh
  let portsd := actualPaperPhysicalWitnessCanonicalPorts85 wd serre Eq₁ Kperf m namedD lh
  let X := Pc.actualPreparedCor85SideOfWitness81 hcc Kar Dc fc wc hilb serre portsc
  let Y := Pd.actualPreparedCor85SideOfWitness81 hcd Kar Dd fd wd hilb serre portsd
  let CF := Classical.choice (cfCommonCoefficientField_exists31 K ℝ)
  letI : CharZero CF.L := cfCommonCoefficientField_charZero31 CF
  fun unique graph nativeDR => by
    have cosC : X.ownEnvelope :=
      actualPaperPhysicalWitnessOwnEnvelope85 wc serre Eq₀ Kperf m namedC lh cosNamedC
    exact originalActualCor85FromTwoPreparedOwnSides85 X Y
      inj roots cb euler base lh cosC
      hNamed hCW hCW' hStacks hStacks' Js Jl Ks Kl Kperfect h7
      ch nul ex crossing period takE takF ne unique graph nativeDR

#print axioms originalActualCor85FromOwnUPhysicalWitnesses85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
