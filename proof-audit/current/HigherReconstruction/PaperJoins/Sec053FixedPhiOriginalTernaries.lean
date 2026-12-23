import HigherReconstruction.PaperJoins.Sec053OriginalGeometricFixedPhiIntegrated
import HigherReconstruction.PaperJoins.Sec053OriginalLHTernaryPeifferClass

/-! The two K's below are constructed from the two supplied strictly unital
minimal models' *own ternary operations*, on the actual even inputs. No arbitrary
section, second Taylor lift, or equality with Peiffer is a premise. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic

def originalOrdinaryCentralK53 (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    Set (FixedPhi.Ordinary.HH A.pack.chart.actions 3) := by
  letI := A.active
  let W := (C R M).data k
  let P := (nativeWordPack53 A).chart
  let u := originalLHPeifferChoice53 W F
  let p := nativeCoefficients53 A A.model ar ld u
  exact P.phiStar A.pack.chart (actual (T:=R) (M:=M) k).symm 3 ''
    P.canonicalCyclic (originalLHActualTernaryCycle53 W F p)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 900000 in
theorem originalOrdinaryCentralK53_read (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (s t : (balanced ((C R M).data k)).Choice) :
    originalOrdinaryCentralK53 A ar ld F = nativeStableK53 A ar ld s t := by
  letI := A.active
  let W := (C R M).data k
  let P := (nativeWordPack53 A).chart
  let u := originalLHPeifferChoice53 W F
  let p := nativeCoefficients53 A A.model ar ld u
  have cycle : originalLHActualTernaryCycle53 W F p = -(p.cycle u) := by
    apply Subtype.ext
    funext a b c
    exact originalLHTernary_eq_own_cocycle53 W F p a b c
  have own : originalOrdinaryCentralK53 A ar ld F = nativeStableK53 A ar ld u u :=
    congrArg (fun h => P.phiStar A.pack.chart (actual (T:=R) (M:=M) k).symm 3 ''
      P.canonicalCyclic h) cycle
  exact own.trans (nativeStableKIndependent53 A ar ar ld ld u u s t)

variable {R' N : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]



set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem paperFixedPhiOriginalTernaries53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (iwA : OnLengths R k (Module.End R (R × M)) A.hull.E)
    (iwB : OnLengths R' k (Module.End R' (R' × N)) B.hull.E)
    (roots : Block.RootCondition k)
    (FA : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (FB : letI := B.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R' N).data k)))
    (bclA : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k))
    (bclB : letI := B.active; NCCR.Restriction (presentation ((C R' N).data k)) ((C R' N).read k))
    (LA LB : AlgebraDG k)
    (boothA : Booth (full ((C R M).data k)) LA) (perA : PeriodUnit LA (-2))
    (boothB : Booth (full ((C R' N).data k)) LB) (perB : PeriodUnit LB (-2))
    (cos : letI := A.active
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
      A.pack.chart.phiStar B.pack.chart φ 3 '' originalOrdinaryCentralK53 A aAR aLD FA =
        originalOrdinaryCentralK53 B bAR bLD FB := by
  letI := A.active
  letI := B.active
  let u := originalLHPeifferChoice53 ((C R M).data k) FA
  let v := originalLHPeifferChoice53 ((C R' N).data k) FB
  have fixed := originalFixedPhiOnTwoGivenNCCRs53 A B φ aAR aLD bAR bLD
    u u v v iwA iwB roots FA FB bclA bclB LA LB boothA perA boothB perB cos
  rw [originalOrdinaryCentralK53_read A aAR aLD FA u u,
    originalOrdinaryCentralK53_read B bAR bLD FB v v]
  exact fixed

#print axioms originalOrdinaryCentralK53_read
#print axioms paperFixedPhiOriginalTernaries53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end