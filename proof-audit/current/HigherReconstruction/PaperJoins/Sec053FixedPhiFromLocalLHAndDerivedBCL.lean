import HigherReconstruction.PaperJoins.Sec053ActualEveryFullDualHHClassRepresentative
import HigherReconstruction.HHBCKAdjoin
import HigherReconstruction.HHBCKBCLStatement

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

set_option maxRecDepth 6500 in
set_option maxHeartbeats 900000 in
theorem originalTernaryLineIndependentOfFibre53 (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F G : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    originalOrdinaryCentralK53 A ar ld F = originalOrdinaryCentralK53 A ar ld G := by
  letI := A.active
  let s := originalLHPeifferChoice53 ((C R M).data k) F
  exact (originalOrdinaryCentralK53_read A ar ld F s s).trans
    (originalOrdinaryCentralK53_read A ar ld G s s).symm

variable {R' N : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem paperFixedPhiFromTwoOriginalRestrictions53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (lh : Anchor.Local.LHInput k) (bcl : NCCR.BCL.NativeBCL k)
    (LA LB : AlgebraDG k)
    (boothA : Booth (full ((C R M).data k)) LA) (perA : PeriodUnit LA (-2))
    (boothB : Booth (full ((C R' N).data k)) LB) (perB : PeriodUnit LB (-2))
    (cos : letI := A.active
           let F := originalPeifferLHFibre51 ((C R M).data k) lh
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) F) F.minimal.unary) :
    ∀ (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
      (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k))),
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
    let jA := originalCechHHMark53 A.pack.chart A.supporting 3
    let jB := originalCechHHMark53 B.pack.chart B.supporting 3
    let theta := (jA.symm.trans (A.pack.chart.phiStar B.pack.chart φ 3)).trans jB
    theta '' (jA '' originalOrdinaryCentralK53 A aAR aLD FA) =
      jB '' originalOrdinaryCentralK53 B bAR bLD FB := by
  intro F G
  letI := A.active
  letI := B.active
  let X := (C R M).data k
  let Y := (C R' N).data k
  let F₀ := originalPeifferLHFibre51 X lh
  let G₀ := originalPeifferLHFibre51 Y lh
  obtain ⟨ff⟩ := NCCR.BCL.native_on_adjoin X bcl
  obtain ⟨gg⟩ := NCCR.BCL.native_on_adjoin Y bcl
  have h := paperFixedPhiOriginalUnreducedCechTernaries53 A B φ aAR aLD bAR bLD
    iwA iwB roots F₀ G₀ (NCCR.BCL.linear_restriction X ff) (NCCR.BCL.linear_restriction Y gg)
    LA LB boothA perA boothB perB cos
  simpa only [originalTernaryLineIndependentOfFibre53 A aAR aLD F₀ F,
    originalTernaryLineIndependentOfFibre53 B bAR bLD G₀ G] using h

#print axioms originalTernaryLineIndependentOfFibre53
#print axioms paperFixedPhiFromTwoOriginalRestrictions53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
