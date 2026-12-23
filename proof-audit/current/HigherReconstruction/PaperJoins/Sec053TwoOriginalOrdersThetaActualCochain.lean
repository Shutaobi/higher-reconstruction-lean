import HigherReconstruction.PaperJoins.Sec053ThetaReverseOrdinaryOnCech
import HigherReconstruction.PaperJoins.Sec053OriginalOrderCechSupportingRadical
import HigherReconstruction.PaperJoins.Sec053OriginalGeometricFixedPhiIntegrated

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open FiniteQuotient FiniteQuotient.Standard D5Contact.Formal.Geometry
open Fibre Fibre.Frame ResidueDual IsLocalRing
open CechSupport CechSupport.Lift.OriginalReductionPC
universe u

namespace Order.NoRollPC
open ResidueDual.Series PeifferLinear PeifferBridge TwoTerm

section Small
variable {k X R S M N C₀ D E : Type u} [Field k]
    [Ring X] [Algebra k X] [Ring C₀] [Algebra k C₀] [Algebra (O k) C₀] [IsScalarTower k (O k) C₀]
    [CommRing R] [Algebra k R] [IsLocalRing R] [AddCommGroup M]
    [Module R M] [Module k M] [IsScalarTower k R M]
    [CommRing S] [Algebra k S] [IsLocalRing S] [AddCommGroup N]
    [Module S N] [Module k N] [IsScalarTower k S N]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E] [IsLocalRing (O k)]

/-- Both uses of transport_class and the pointwise push refer to one and the
same ordinary cycle y, with no native Order, word algebra, or matrix factorization
unfolded in this proof. -/
private theorem twoOrdinaryStages53 (P : Parameter k X C₀)
    (F : Parameter k (Stable R M) D) (G : Parameter k (Stable S N) E)
    (α : X ≃ₐ[k] Stable R M) (θ : Stable R M ≃ₐ[k] Stable S N)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) F)
    (r : Lift (AlgEquiv.refl : Stable S N ≃ₐ[k] Stable S N) G)
    (x : FixedPhi.Ordinary.cycles P.actions 3)
    (hF : (Ideal.span ({algebraMap R (Subalgebra.center R (Stable R M)) l.t} :
        Set (Subalgebra.center R (Stable R M)))).radical =
        (⊥ : Ideal (Subalgebra.center R (Stable R M))).jacobson)
    (hG : (Ideal.span ({algebraMap S (Subalgebra.center S (Stable S N)) r.t} :
        Set (Subalgebra.center S (Stable S N)))).radical =
        (⊥ : Ideal (Subalgebra.center S (Stable S N))).jacobson) :
    let y : FixedPhi.Ordinary.cycles F.actions 3 :=
      FixedPhi.Ordinary.pushCycle (P.intrinsic F α).change 3 x
    F.phiStar G θ 3 (P.phiStar F α 3 (FixedPhi.Ordinary.classOf P.actions 3 x)) =
      FixedPhi.Ordinary.classOf G.actions 3 (FixedPhi.Ordinary.pushCycle (F.intrinsic G θ).change 3 y) ∧
    ∃ (m : ℕ) (c : Subring.center (Stable R M)),
      (algebraMap R (Stable R M) l.t)^m =
        θ.symm (algebraMap S (Stable S N) r.t) * (c : Stable R M) ∧
      ∀ (w : List (Stable S N)) (n : ℕ) (v : Stable S N),
        omegaOnUnreducedCech51 AlgEquiv.refl G r
          ((FixedPhi.Ordinary.pushCycle (F.intrinsic G θ).change 3 y).val w)
          (Loc.layer r.t (Stable S N) n v) =
        omegaOnUnreducedCech51 AlgEquiv.refl F l (y.val (w.map θ.symm))
          (Loc.layer l.t (Stable R M) (m*n) ((c : Stable R M)^n * θ.symm v)) := by
  let y : FixedPhi.Ordinary.cycles F.actions 3 := FixedPhi.Ordinary.pushCycle (P.intrinsic F α).change 3 x
  constructor
  · exact (congrArg (F.phiStar G θ 3)
      (FixedPhi.Ordinary.transport_class (P.intrinsic F α).change 3 x)).trans
      (FixedPhi.Ordinary.transport_class (F.intrinsic G θ).change 3 y)
  · obtain ⟨m,c,h,ev⟩ := originalOrdinaryPushOnReverseFraction53 F G θ l r hF hG
    exact ⟨m,c,h,ev y.val⟩
end Small

attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian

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
set_option maxHeartbeats 1500000 in
/-- This is the signed generator used by nativeStableK53, with both original
markings retained.  The first equality is in ordinary HH³ modulo boundaries.
The second evaluates that very representative, with a single denominator
change valid for every word, exponent and unreduced numerator. -/
theorem originalMarkedThetaCochain_onOriginalFraction53
    (θ : Stable R M ≃ₐ[k] Stable S N) (ar : A.ARAt A.model) (ld : A.stacksAt)
    (s t : (balanced ((C R M).data k)).Choice) :
    let P : Parameter k ((C R M).A k) A.pack.R := (nativeWordPack53 A).chart
    let p : Coefficients (balanced ((C R M).data k)) s P.actions := nativeCoefficients53 A A.model ar ld s
    let α : ((C R M).A k) ≃ₐ[k] Stable R M := (actual (T:=R) (M:=M) k).symm
    let x : FixedPhi.Ordinary.cycles P.actions 3 := FixedPhi.Ordinary.fromCycle P.actions (-(p.cycle t))
    let y : FixedPhi.Ordinary.cycles A.pack.chart.actions 3 := FixedPhi.Ordinary.pushCycle (P.intrinsic A.pack.chart α).change 3 x
    A.pack.chart.phiStar B.pack.chart θ 3
        (P.phiStar A.pack.chart α 3 (FixedPhi.Ordinary.classOf P.actions 3 x)) =
      FixedPhi.Ordinary.classOf B.pack.chart.actions 3
        (FixedPhi.Ordinary.pushCycle (A.pack.chart.intrinsic B.pack.chart θ).change 3 y) ∧
    ∃ (m : ℕ) (c : Subring.center (Stable R M)),
      (algebraMap R (Stable R M) A.supporting.t)^m =
        θ.symm (algebraMap S (Stable S N) B.supporting.t) * (c : Stable R M) ∧
      ∀ (w : List (Stable S N)) (n : ℕ) (v : Stable S N),
        omegaOnUnreducedCech51 AlgEquiv.refl B.pack.chart B.supporting
          ((FixedPhi.Ordinary.pushCycle (A.pack.chart.intrinsic B.pack.chart θ).change 3 y).val w)
          (Loc.layer B.supporting.t (Stable S N) n v) =
        omegaOnUnreducedCech51 AlgEquiv.refl A.pack.chart A.supporting
          (y.val (w.map θ.symm))
          (Loc.layer A.supporting.t (Stable R M) (m*n) ((c : Stable R M)^n * θ.symm v)) := by
  let P : Parameter k ((C R M).A k) A.pack.R := (nativeWordPack53 A).chart
  let α : ((C R M).A k) ≃ₐ[k] Stable R M := (actual (T:=R) (M:=M) k).symm
  let p : Coefficients (balanced ((C R M).data k)) s P.actions := nativeCoefficients53 A A.model ar ld s
  let x : FixedPhi.Ordinary.cycles P.actions 3 := FixedPhi.Ordinary.fromCycle P.actions (-(p.cycle t))
  exact twoOrdinaryStages53 P A.pack.chart B.pack.chart α θ A.supporting B.supporting x
    (originalOrderCechSupportingRadical53 A) (originalOrderCechSupportingRadical53 B)

#print axioms originalMarkedThetaCochain_onOriginalFraction53
end Order.NoRollPC
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end
