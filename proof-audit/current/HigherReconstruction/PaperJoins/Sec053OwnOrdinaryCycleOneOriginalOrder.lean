import HigherReconstruction.PaperJoins.Sec053FixedPhiOriginalTernaries
import HigherReconstruction.PaperJoins.Sec053UnreducedThetaDenominatorAndDual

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

theorem actualSelectedCyclicPush53 {k A B D E : Type u} [Field k] [Ring A] [Ring B]
    [Ring D] [Ring E] [Algebra k A] [Algebra k B] [Algebra k D] [Algebra k E]
    [Algebra (O k) D] [Algebra (O k) E] [IsScalarTower k (O k) D] [IsScalarTower k (O k) E]
    [IsLocalRing (O k)] (P : Parameter k A D) (Q : Parameter k B E) (φ : A ≃ₐ[k] B)
    (n : ℤ) (x : FixedPhi.Ordinary.cycles P.actions n) :
    P.phiStar Q φ n '' FixedPhi.cyclic (Subring.center D) (FixedPhi.Ordinary.classOf P.actions n x) =
      FixedPhi.cyclic (Subring.center E) (FixedPhi.Ordinary.classOf Q.actions n
        (FixedPhi.Ordinary.pushCycle (P.intrinsic Q φ).change n x)) := by
  let e := (P.intrinsic Q φ).change
  exact (FixedPhi.transport_cyclic e.centre (FixedPhi.Ordinary.transportEquiv e n)
    (FixedPhi.Ordinary.centre_action e n) (FixedPhi.Ordinary.classOf P.actions n x)).trans
    (congrArg (FixedPhi.cyclic (Subring.center E)) (FixedPhi.Ordinary.transport_class e n x))

attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R] (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]


open HHBarMap HHBarMap.DGSide MinimalIngress Periodic


set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
/-- The normalized closed ordinary cochain in A itself is the image of this
particular fibre's own ternary, with its own Peiffer coefficient calibration. -/
def originalOwnStableCycle53 (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    FixedPhi.Ordinary.cycles A.pack.chart.actions 3 := by
  letI := A.active
  let W := (C R M).data k
  let P := (nativeWordPack53 A).chart
  let u := originalLHPeifferChoice53 W F
  let p := nativeCoefficients53 A A.model ar ld u
  let x := FixedPhi.Ordinary.fromCycle P.actions (originalLHActualTernaryCycle53 W F p)
  exact FixedPhi.Ordinary.pushCycle (P.intrinsic A.pack.chart (actual (T:=R) (M:=M) k).symm).change 3 x

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1400000 in
theorem originalOwnStableCycle_givesK53 (ar : A.ARAt A.model) (ld : A.stacksAt)
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k))) :
    originalOrdinaryCentralK53 A ar ld F =
      FixedPhi.cyclic (Subring.center A.pack.R)
        (FixedPhi.Ordinary.classOf A.pack.chart.actions 3 (originalOwnStableCycle53 A ar ld F)) := by
  letI := A.active
  let W := (C R M).data k
  let P := (nativeWordPack53 A).chart
  let u := originalLHPeifferChoice53 W F
  let p := nativeCoefficients53 A A.model ar ld u
  let x := FixedPhi.Ordinary.fromCycle P.actions (originalLHActualTernaryCycle53 W F p)
  exact actualSelectedCyclicPush53 P A.pack.chart (actual (T:=R) (M:=M) k).symm 3 x

#print axioms originalOwnStableCycle53
#print axioms originalOwnStableCycle_givesK53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
