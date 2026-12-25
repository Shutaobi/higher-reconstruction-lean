import HigherReconstruction.PaperJoins.Sec085InitialKLiteralNamedRightData
import HigherReconstruction.PaperJoins.Sec085ActualWHcNativeCoreFromLiteralPsi

/-! Consume the generic named Keller/source data on the exact original
Hc witness's marked complement M₀. There is no change of module or
scalar action. The output uses the single selected initial source K₀;
no quotient extension or independent Booth comparison is a premise. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory IsLocalRing
open HigherReconstruction.D5Contact.Formal.Geometry
open HigherReconstruction.D5Contact.Formal.Geometry.Affine
open HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open HigherReconstruction.D5Contact.Formal.Geometry.Cech Time
open HROriginalKMIndependentOldRawAtlas HROriginalPublishedCentralCut
open HROriginalPublishedIndependentCompleted HROriginalPublishedIndependentArc
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay
open PrimeGrowth Characteristic.K.HExt.Polar
open FiniteQuotient.Recognition.Periodic
open ResidueDual PeifferLinear PeifferBridge TwoTerm
open Fibre.MF.ProbeModel
open HigherReconstruction.PointRecovery.Morita
open Periodic.Cat Periodic.Cat.DG
attribute [local instance] First.four
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring
  HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.Fibre.residue
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
variable {K : Type} [Field K] [CharZero K] {c i : K} {hi : i^2=-1}
variable {U : (independentOldRawScheme K).Modules}
variable {U₀ : (independentOldZeroCartanScheme K).Modules}
variable {T : (publishedIndependentCompleted K c i hi).Modules}
variable {V₀ Vt : (publishedCompletedCentralSurface K c i hi).Modules}
variable {P : NativeD5WholeCentralSameOriginalUnits K c i hi
  (U:=U) (U₀:=U₀) (T:=T) (V₀:=V₀) (Vt:=Vt)}
variable {hc : P.oldToCompleted.IsCanonicalPullbackUnit}
variable {Kar : NativeActualOriginalKarMarkedChoice U}
variable {D : NativeD5PublishedCompletedExactTraceInputs K c i hi T}
variable {fT : ∀ a,NativeActualTPointwiseSplit T (nativeD5PublishedCompletedOrderedAtlas K c i hi a)}



open HigherReconstruction.PointRecovery.Morita Characteristic.K.HExt.Polar.BRTV
open Characteristic.K.HExt.Polar.BRTV.Fibre
open FormalDiagonalHessian
open Periodic.Cat Periodic.Cat.DG
open Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh KoszulBounded31 DiagonalMixed
def actualPaperPhysicalWitnessHcKellerRightData85
    (W : NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81 P hc Kar D fT)
    (_serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
    (Perf : Cat.Perfect.{0,1} K)
    (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 K)) : Type _ :=
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar W.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar W.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D W.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := W.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (W.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c _serre).1
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  NativeSelectedLiteralKellerRightData85 K (Local.BaseRing c) M₀ Perf frame

variable (W : NativeD5WholeCentralSameOriginalUnits.ActualPaperPhysicalCor85Witness81 P hc Kar D fT)
variable (serre : Height.Serre (HigherReconstruction.D5Contact.Formal.S K))
variable (Perf : Cat.Perfect.{0,1} K)
variable (frame : KellerTabuada410ModelFrame85 (NativeLargeDGCat85 K))

def actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85
    (x : actualPaperPhysicalWitnessHcKellerRightData85 W serre Perf frame)
    (hDr : Table.Drinfeld34PublishedLiteralPretriangulated31 K)
    (cw : CW93PublishedFiniteStatement31 K (Local.BaseRing c))
    (st : NativeDepthSingletonExtendStacks090R31 (Formal.S K))
    (pub : PublishedPhysicalDGUniversal85 K)
    (fib : NativeKellerPhysicalFibrancyRead85 K frame) :
    actualPaperPhysicalWitnessHcLiteralRightInput85 W Perf.selectInitialSourceRawFlags85 := by
  let j₀ := P.originalActualPulledStructureInclusion81 Kar
  let p₀ := P.originalActualPulledStructureProjection81 hc Kar
  let sp := P.originalActualPulledStructureSplit81 hc Kar
  let M₀ := NativeD5PublishedCompletedMarkedComplement K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementModule K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround K c i hi j₀ p₀ sp
  letI := nativeD5PublishedCompletedComplementGround_tower K c i hi j₀ p₀ sp
  letI := P.originalActualPublishedAmbientComplementModule81 hc Kar
  letI := P.originalActualPublishedAmbientComplementTower81 hc Kar
  let A₀ := P.originalActualPublishedReducedKarSections81 hc Kar W.cut
  letI : ∀ j,Module (centralRing K) (A₀ j) := fun j =>
    nativeActualGlobalSectionBaseModule (nativeD5PublishedCentralGamma K c i hi)
      (P.originalActualPublishedReducedKarSummand81 hc Kar W.cut j).summand
  let nf := P.originalActualPublishedMarkedComplementNoFree81 hc Kar D W.mckT
  letI : Module.Finite (Local.BaseRing c) M₀ := W.result.1
  letI : Nontrivial M₀ := by
    rcases subsingleton_or_nontrivial M₀ with h|h
    · exact (W.result.2.1 (Module.Free.of_subsingleton _ _)).elim
    · exact h
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M₀).A K) := Standard.nonzero K nf
  exact nativeSelectedLiteralKellerRightDataToRight85 K (Local.BaseRing c) M₀ Perf frame
    x (First.germ c) hDr cw st pub fib

#print axioms actualPaperPhysicalWitnessHcLiteralRightFromChosenKeller85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
