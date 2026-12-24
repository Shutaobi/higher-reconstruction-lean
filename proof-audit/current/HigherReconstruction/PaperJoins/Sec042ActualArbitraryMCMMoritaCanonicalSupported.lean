import HigherReconstruction.NQQuotient
import HigherReconstruction.PaperJoins.Sec042ActualNormalizedChartToCanonicalSupported
import HigherReconstruction.DiagonalWalkActualStandardFromPublished31
import HigherReconstruction.PaperJoins.Sec021OriginalFourFromKellerPerfectAndSameSizeLaw

/-! Arbitrary dimensional original nonfree MCM comparison: connect the
actual intrinsic closed-world path to the actual canonical supported SY
models via the two respective original normalized charts. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual.Node.Chart OneCurve.Four
open Periodic.Cat Periodic.Cat.DG PrimeGrowth.Hypersurface
open Characteristic.K.HExt.Polar
open BRTV BRTV.Fibre BRTV.Source.Raw
open FormalDiagonalHessian DiagonalMixed BoundedCoh KoszulBounded31
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Hyperbolic
open HigherReconstruction.Characteristic.K.Axis.MatrixBar.FirstJet
open PointRecovery.Morita PointRecovery.Morita.Hoch
attribute [local instance] Original.add Original.mod Original.finite
  Common.add Common.mod Common.finite
variable {I J k R U M N : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing R] [Algebra k R] [IsLocalRing R]
  [CommRing U] [Algebra k U] [IsLocalRing U]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M] [Module.Finite R M]
  [AddCommGroup N] [Module U N] [Module k N] [IsScalarTower k U N] [Module.Finite U N]
  {E : Equation k I R} {F : Equation k J U}
  {K : Cat.Perfect.{0,1} k} {m : Morse k}

set_option maxRecDepth 15000 in
set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 225000 in
/-- The original nonfree MCM comparison has arbitrary dimensions i,j.
First recover the literal closed-point paths by the original NQ period
proof. Then transport these *closed-world* paths, not the whole old
singularity worlds, through the original normalized chart on each side
to the true canonical supported models. The Takahashi/Buchweitz inputs
are their actual named support theorems and the single Booth comparison
on each actual map. No Order, NCCR or selected primitive marking. -/
theorem originalArbitraryMCMMoritaToActualCanonicalSupported42
    (a : BoothSite E M K m) (b : BoothSite F N K m)
    (non : ¬ Module.Free R M) (non' : ¬ Module.Free U N)
    {i j : ℕ} (di : Dimension R i) (dj : Dimension U j)
    (base : Depth.AtLeast R R i) (base' : Depth.AtLeast U U j)
    (cm : Depth.AtLeast R M i) (cm' : Depth.AtLeast U N j)
    (u : AllCM.Buchweitz a.sg a.Γ i) (v : AllCM.Buchweitz b.sg b.Γ j)
    (tak : AllCM.Classification u.C) (tak' : AllCM.Classification v.C)
    (booth : a.Nonpositive i) (booth' : b.Nonpositive j)
    (p : Cat.Path (K.perf (full ((C R M).data k))) (K.perf (full ((C U N).data k))))
    (loc : p.Models (K.model (full ((C R M).data k))) (K.model (full ((C U N).data k))))
    (hNamed : Table.Drinfeld34PublishedLiteralPretriangulated31 k)
    (hCW : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.CW93PublishedFiniteStatement31 k R) (hCW' : HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.CW93PublishedFiniteStatement31 k U)
    (hStacks : Fibre.NativeDepthSingletonExtendStacks090R31 (P k I))
    (hStacks' : Fibre.NativeDepthSingletonExtendStacks090R31 (P k J))
    (Js : ∀ C : PointRecovery.Morita.Category.{0,0,0} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Jl : ∀ C : PointRecovery.Morita.Category.{0,0,1} k,
      Table.Walk.LiteralLowenSuspendedQuiverJacobi31 C.dg)
    (Ks : OrdinaryKellerGraphLaw31.{0,0,0} k) (Kl : OrdinaryKellerGraphLaw31.{0,0,1} k)
    (Kperfect : KellerActualRepGeneratesOrdinaryRestriction25.{0,0} k) :
    Nonempty (OnPerfect (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=R)).supported
      (HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=U)).supported) := by
  let A := a.supply booth di cm (a.order_cm base u tak)
  let B := b.supply booth' dj cm' (b.order_cm base' v tak')
  obtain ⟨path⟩ := A.recover_supported B non non' p loc
  have H := (actualWalkStandardFromPublished31.{0,0} Js Jl Ks Kl
    (originalAcrossOrdinaryKellerFromLargeSameSize25 Kl)
    (kellerActualRepGenerates_to_frozenSplitGeneration25 Kperfect)).uniform
  obtain ⟨leftOld⟩ := (a.original.normalized m a.normalization).supported (E.split_nz m)
  obtain ⟨rightOld⟩ := (b.original.normalized m b.normalization).supported (F.split_nz m)
  obtain ⟨leftNew⟩ := originalNormalizedChartToCanonicalSupported42 (E.split m) (E.chart m)
    (E.split_nz m) hNamed hCW hStacks H
  obtain ⟨rightNew⟩ := originalNormalizedChartToCanonicalSupported42 (F.split m) (F.chart m)
    (F.split_nz m) hNamed hCW' hStacks' H
  let r := (leftNew.symm.trans leftOld).trans (path.route.trans (rightOld.symm.trans rightNew))
  let LA := Fibre.constructedProjectiveQuartetInputsOfStacks090R31
    (Source.presentation (E.split m) (E.chart m)) (Source.regular_fibre (E.split m) (E.split_nz m))
    (Fintype.card I - 1) (Source.normalizedEquationCardPred31 (E.split m) (E.split_nz m))
    hNamed (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 R) hCW hStacks
  let LB := Fibre.constructedProjectiveQuartetInputsOfStacks090R31
    (Source.presentation (F.split m) (F.chart m)) (Source.regular_fibre (F.split m) (F.split_nz m))
    (Fintype.card J - 1) (Source.normalizedEquationCardPred31 (F.split m) (F.split_nz m))
    hNamed (nativeBoundedProjectiveLiftStacks0649_fromLiteralCone31 U) hCW' hStacks'
  let src := HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=R)
  let tgt := HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31.actualSYReferenceSingularity31 k (R:=U)
  exact ⟨intrinsicPerf src.supported
      (Hyperbolic.supported_ready ((E.split m).preserves_nonzero (E.split_nz m))
        (E.split m).normalized.chart.h (LA.orlov31 (Source.regular_fibre (E.split m) (E.split_nz m)))),
    intrinsicPerf tgt.supported
      (Hyperbolic.supported_ready ((F.split m).preserves_nonzero (F.split_nz m))
        (F.split m).normalized.chart.h (LB.orlov31 (Source.regular_fibre (F.split m) (F.split_nz m)))),
    r⟩

#print axioms originalArbitraryMCMMoritaToActualCanonicalSupported42
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
