import HigherReconstruction.PaperJoins.Sec053OwnOrdinaryCycleOneOriginalOrder
import HigherReconstruction.PaperJoins.Sec053TwoOriginalOrdersThetaActualCochain

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open HHBarMap HHBarMap.DGSide MinimalIngress Periodic
open CechSupport CechSupport.Lift.OriginalReductionPC
universe u

attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
variable {k R M S N : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [AddCommGroup N] [Module S N] [Module.Finite S N] [Module k N] [IsScalarTower k S N]
    [IsAdicComplete (maximalIdeal S) S] (B : Order k S N)


set_option maxRecDepth 6500 in
set_option maxHeartbeats 1300000 in
theorem originalThetaOwnTernaryLineAndFractions53
    (φ : Stable R M ≃ₐ[k] Stable S N) (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    let y := originalOwnStableCycle53 A ar ld F
    let z := FixedPhi.Ordinary.pushCycle (A.pack.chart.intrinsic B.pack.chart φ).change 3 y
    A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A ar ld F =
        FixedPhi.cyclic (Subring.center B.pack.R) (FixedPhi.Ordinary.classOf B.pack.chart.actions 3 z) ∧
    ∃ (m : ℕ) (c : Subring.center (Stable R M)),
      (algebraMap R (Stable R M) A.supporting.t)^m =
        φ.symm (algebraMap S (Stable S N) B.supporting.t) * (c : Stable R M) ∧
      ∀ (w : List (Stable S N)) (n : ℕ) (v : Stable S N),
        omegaOnUnreducedCech51 AlgEquiv.refl B.pack.chart B.supporting (z.val w)
          (Loc.layer B.supporting.t (Stable S N) n v) =
        omegaOnUnreducedCech51 AlgEquiv.refl A.pack.chart A.supporting (y.val (w.map φ.symm))
          (Loc.layer A.supporting.t (Stable R M) (m*n) ((c : Stable R M)^n * φ.symm v)) := by
  let y := originalOwnStableCycle53 A ar ld F
  constructor
  · exact (congrArg (Set.image (A.pack.chart.phiStar B.pack.chart φ 3))
      (originalOwnStableCycle_givesK53 A ar ld F)).trans (actualSelectedCyclicPush53 A.pack.chart B.pack.chart φ 3 y)
  · obtain ⟨m,c,h,ev⟩ := originalOrdinaryPushOnReverseFraction53
      A.pack.chart B.pack.chart φ A.supporting B.supporting
      (originalOrderCechSupportingRadical53 A) (originalOrderCechSupportingRadical53 B)
    exact ⟨m,c,h,ev y.val⟩

#print axioms originalThetaOwnTernaryLineAndFractions53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
