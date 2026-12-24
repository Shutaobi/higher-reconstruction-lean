import HigherReconstruction.PaperJoins.Sec053GivenFullZigzagActualOmegaAndK
import HigherReconstruction.PaperJoins.Sec053OriginalGeometricFixedPhiIntegrated

/-! Native stable K necessity for the given full zigzag, isolated from
the actual two Tor comparisons and the LH-selected sufficient direction.
First prove the marking-square manipulation with symbolic word parameters;
do not rewrite the full concretely elaborated native charts. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
open HHPrimitive HHPrimitive.COS Periodic D5Contact.Formal.Geometry
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge
attribute [local instance] Series.isLocal Series.isNoetherian
universe u

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2000000 in
theorem givenOriginalZigzagTransportedOrdinaryK53
    {k Λ Γ D E S T : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [Ring Γ] [Algebra k Γ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]
    [Ring S] [Algebra k S] [Ring T] [Algebra k T]
    (W : HAdjoin.Data k Λ) (V : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial V.words.fragment.H0]
    (P : Parameter k W.words.fragment.H0 D)
    (Q : Parameter k V.words.fragment.H0 E)
    (F : Parameter k S D) (G : Parameter k T E)
    (α : W.words.fragment.H0 ≃ₐ[k] S) (φ : S ≃ₐ[k] T)
    (β : V.words.fragment.H0 ≃ₐ[k] T)
    (s : (balanced W).Choice) (r : (balanced V).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s P.actions)
    (q : PeifferBridge.Coefficients (balanced V) r Q.actions)
    (t : (balanced W).Choice) (v : (balanced V).Choice)
    (z : Zigzag (full W) (full V))
    (hz : ∀ x, β (fullH0 V (z.equiv 0 x)) = φ (α (fullH0 W x))) :
    F.phiStar G φ 3 '' (P.phiStar F α 3 '' P.canonicalCyclic (-(p.cycle t))) =
      Q.phiStar G β 3 '' Q.canonicalCyclic (-(q.cycle v)) := by
  let θ := (α.trans φ).trans β.symm
  let X := P.canonicalCyclic (-(p.cycle t))
  let Y := Q.canonicalCyclic (-(q.cycle v))
  have mark : ∀ x, fullH0 V (z.equiv 0 x)=θ (fullH0 W x) := by
    intro x
    apply β.injective
    exact (hz x).trans (β.apply_symm_apply (φ (α (fullH0 W x)))).symm
  have h : P.phiStar Q θ 3 '' X = Y :=
    givenOriginalZigzagOrdinaryK53 W V P Q θ s r p q t v z mark
  have sq : θ.trans β = α.trans φ := by
    ext x
    exact β.apply_symm_apply (φ (α x))
  change F.phiStar G φ 3 '' (P.phiStar F α 3 '' X) = Q.phiStar G β 3 '' Y
  rw [P.phiStar_image F G α φ 3 X, ← sq,
    ← P.phiStar_image Q G θ β 3 X, h]

#print axioms givenOriginalZigzagTransportedOrdinaryK53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone HHBarMap HHBarMap.DGSide Periodic
open MinimalIngress
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
    (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]
variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 9500 in
set_option maxHeartbeats 2200000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Literal necessity for the given original stable ordinary isomorphism.
The same zigzag realizes precisely phi. The already proved necessity in the
word-coordinate parameter is conjugated to the genuine native stable
parameter, using the two DIFFERENT actual quotient markings. -/
theorem originalGivenFullZigzagNecessityOnNativeStableK53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (s t : (balanced ((C R M).data k)).Choice) (r v : (balanced ((C R' N).data k)).Choice)
    (z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)))
    (hz : ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) :
    A.pack.chart.phiStar B.pack.chart φ 3 '' nativeStableK53 A aAR aLD s t =
      nativeStableK53 B bAR bLD r v := by
  letI := A.active
  letI := B.active
  let W := (C R M).data k
  let V := (C R' N).data k
  let P := (nativeWordPack53 A).chart
  let Q := (nativeWordPack53 B).chart
  let F := A.pack.chart
  let G := B.pack.chart
  let α := (actual (T:=R) (M:=M) k).symm
  let β := (actual (T:=R') (M:=N) k).symm
  let p := nativeCoefficients53 A A.model aAR aLD s
  let q := nativeCoefficients53 B B.model bAR bLD r
  exact HigherReconstruction.PeifferBar.Adjoined.Modifying.Represents.givenOriginalZigzagTransportedOrdinaryK53
    W V P Q F G α φ β s r p q t v z hz

#print axioms originalGivenFullZigzagNecessityOnNativeStableK53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
