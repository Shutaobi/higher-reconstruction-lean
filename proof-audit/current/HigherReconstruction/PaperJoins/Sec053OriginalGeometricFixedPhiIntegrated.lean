import HigherReconstruction.IWWindow
import HigherReconstruction.IKCompare
import HigherReconstruction.ITOrbit
import HigherReconstruction.JXOrder
import HigherReconstruction.PaperJoins.Sec043OriginalDgFromItsGoodQuotient
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferSameOmega
import HigherReconstruction.PaperJoins.Sec051OriginalPeifferLHTransfer
import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion
import HigherReconstruction.PaperJoins.Sec053OriginalThreeStageWithoutRoll

/-! A single fixed-phi criterion on the original two NCCR pairs. All local
declarations below are inputs/calibrations directly consumed by the final
proof; no universal IW premise, artificial envelope, or Unmarked path. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000

namespace Order
open HHBarMap HHBarMap.DGSide NCCR NCCR.IW HHArityCone

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M]
    (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
    [IsAdicComplete (maximalIdeal R) R]

/-- Use IW only on the actual right order and its chosen hull. -/
def inputsOfOriginalOnLengths53
    (h : OnLengths R k (Module.End R (R × M)) A.hull.E) (c : A.ComparisonsAt) :
    letI := A.active; Inputs ((C R M).data k) R := by
  letI := A.active
  exact {
    transfer := c.transfer
    bcl := c.bcl
    dimension := A.high
    E := A.hull.E
    hull := A.hull.seed
    iw := NCCR.IW.matlis A.third h
    L := c.L
    booth := c.booth
    period := c.period }

end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open PeifferLinear PeifferBridge ResidueDual ResidueDual.Series Fibre.Frame.FrameBridgePC
attribute [local instance] Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [IsNoetherianRing R] [IsDomain R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
    (A : Order k R M)

def nativeWordPack53 : Pack k ((C R M).A k) where
  R := A.pack.R
  chart := originalWordParameter (K:=k) (R:=R) (M:=M)
    (B:=Stable R M) (D:=A.pack.R) (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) A.pack.chart

variable [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M] (G : A.Model)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
/-- The original coefficient on the chosen presentation of M; there is no rolled algebra argument. -/
def nativeCoefficients53 (ar : A.ARAt G) (stk : A.stacksAt)
    (s : (balanced ((C R M).data k)).Choice) :
    Coefficients (balanced ((C R M).data k)) s (nativeWordPack53 A).chart.actions :=
  originalPeifferCoefficients (K:=k) (R:=R) (M:=M) (B:=Stable R M) (D:=A.pack.R)
    (H:=A.hull) G.U (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) A.pack.chart
    A.supporting (A.four_three G.U) ar A.res stk s

end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end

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


section Atomic
open HHBarMap HHBarMap.DGSide HigherReconstruction.BarTriangular HigherReconstruction.HHPrimitive.COS.OneObjectSigns
private theorem sameNativeLiteratureEnv53 {I E₀ : Type u} [Ring E₀] [Algebra k E₀]
    (E : HigherReconstruction.HHBarMap.Model k I E₀) (m : ∀ i, E.m [i] = 0) (h : ordinaryCOSForSameModel43 E m) :
    HasEnvelope E m := by
  obtain ⟨U,BU,rho,adj,mate,uq⟩ := h
  obtain ⟨V,r,ev,reads,qr⟩ :=
    originalCOS35OfOrdinaryNormalizedAdjunction43 E m U BU rho adj mate uq
  exact hasEnvelope_of_COS35_sameModel43 E m V r ev reads qr

/-- Avoid hiding the native tensor-module instances behind a local let for W. -/
private theorem nativeWordLineIndependent53 {Λ D : Type u} [Ring Λ] [Algebra k Λ]
    [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (P : ResidueDual.Parameter k W.words.fragment.H0 D)
    (s t r v : (balanced W).Choice)
    (p : Coefficients (balanced W) s P.actions) (q : Coefficients (balanced W) r P.actions) :
    P.canonicalCyclic (-(p.cycle t)) = P.canonicalCyclic (-(q.cycle v)) := by
  let e := (AlgEquiv.refl : W.words.fragment.H0 ≃ₐ[k] W.words.fragment.H0)
  have idW : windowOver W W e := Represents.refl _
  have xx := (P.phiStar_orbit P e (-(p.cycle t)) (-(p.cycle t))).mpr
    ((SignedCriterionPC.window_iff_sameSignedLine W W P P e s s p p t t).mp idW)
  have xy := (P.phiStar_orbit P e (-(p.cycle t)) (-(q.cycle v))).mpr
    ((SignedCriterionPC.window_iff_sameSignedLine W W P P e s r p q t v).mp idW)
  exact xx.symm.trans xy

/-- Two genuinely different ordinary markings. Unlike phiStar_marked for one
endoring, this square never identifies the source and target stable algebras. -/
private theorem twoMarkedImages53
    {S₀ S₁ S₂ S₃ D₀ D₁ D₂ D₃ : Type u}
    [Ring S₀] [Ring S₁] [Ring S₂] [Ring S₃]
    [Algebra k S₀] [Algebra k S₁] [Algebra k S₂] [Algebra k S₃]
    [Ring D₀] [Ring D₁] [Ring D₂] [Ring D₃]
    [Algebra k D₀] [Algebra k D₁] [Algebra k D₂] [Algebra k D₃]
    [Algebra (O k) D₀] [Algebra (O k) D₁] [Algebra (O k) D₂] [Algebra (O k) D₃]
    [IsScalarTower k (O k) D₀] [IsScalarTower k (O k) D₁]
    [IsScalarTower k (O k) D₂] [IsScalarTower k (O k) D₃]
    (P : Parameter k S₀ D₀) (Q : Parameter k S₁ D₁)
    (F : Parameter k S₂ D₂) (H : Parameter k S₃ D₃)
    (α : S₀ ≃ₐ[k] S₂) (φ : S₂ ≃ₐ[k] S₃) (β : S₁ ≃ₐ[k] S₃)
    (n : ℤ) (X : Set (FixedPhi.Ordinary.HH P.actions n)) (Y : Set (FixedPhi.Ordinary.HH Q.actions n)) :
    F.phiStar H φ n '' (P.phiStar F α n '' X) = Q.phiStar H β n '' Y ↔
      P.phiStar Q ((α.trans φ).trans β.symm) n '' X = Y := by
  let θ := (α.trans φ).trans β.symm
  have sq : θ.trans β = α.trans φ := by
    ext x
    exact β.apply_symm_apply (φ (α x))
  have inj (U V : Set (FixedPhi.Ordinary.HH Q.actions n)) :
      Q.phiStar H β n '' U = Q.phiStar H β n '' V ↔ U = V :=
    (Set.image_injective.mpr (Q.phiStar H β n).injective).eq_iff
  change _ ↔ P.phiStar Q θ n '' X = Y
  rw [← inj, P.phiStar_image F H α φ n X, P.phiStar_image Q H θ β n X, sq]
end Atomic

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2200000 in
/-- On the original ordinary stable endomorphism algebra, with its own local
duality parameter and the true first signed coefficient read. -/
def nativeStableK53 (ar : A.ARAt A.model) (stk : A.stacksAt)
    (s t : (balanced ((C R M).data k)).Choice) :
    Set (FixedPhi.Ordinary.HH A.pack.chart.actions 3) :=
  let P := (nativeWordPack53 A).chart
  let p := nativeCoefficients53 A A.model ar stk s
  P.phiStar A.pack.chart (actual (T:=R) (M:=M) k).symm 3 ''
    P.canonicalCyclic (-(p.cycle t))

set_option maxRecDepth 8500 in
set_option maxHeartbeats 2200000 in
/-- Independence is proved using only the reflexive first window and the
already verified signed-window calculation, not the full reconstruction. -/
theorem nativeStableKIndependent53
    (ar ar' : A.ARAt A.model) (stk stk' : A.stacksAt)
    (s t s' t' : (balanced ((C R M).data k)).Choice) :
    nativeStableK53 A ar stk s t = nativeStableK53 A ar' stk' s' t' := by
  letI := A.active
  let W := (C R M).data k
  let P := (nativeWordPack53 A).chart
  let p := nativeCoefficients53 A A.model ar stk s
  let r := nativeCoefficients53 A A.model ar' stk' s'
  exact congrArg (Set.image (P.phiStar A.pack.chart (actual (T:=R) (M:=M) k).symm 3))
    (nativeWordLineIndependent53 ((C R M).data k) P s t s' t' p r)

open HHBarMap HHBarMap.DGSide Periodic
open MinimalIngress

set_option maxRecDepth 9000 in
set_option maxHeartbeats 2000000 in
def literalOneSideComparisons53
    (F : letI := A.active; Anchor.Local.Fibre (originalPeifferCoordinates51 ((C R M).data k)))
    (bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k))
    (L : AlgebraDG k) (booth : Booth (full ((C R M).data k)) L) (period : PeriodUnit L (-2)) :
    A.ComparisonsAt := by
  letI := A.active
  let W := (C R M).data k
  let tr : NCCR.Transfer (presentation W) :=
    ⟨F.frame.I, originalPeifferMinimal51 W F, originalPeifferTransition51 W F,
      originalPeifferTotalQi51 W F, F.minimal.unary, originalPeifferZeroCoordinates51 W F⟩
  exact { transfer := tr, bcl := bcl, L := L, booth := booth, period := period }

variable {R' N : Type u} [CommRing R'] [Algebra k R'] [IsLocalRing R']
    [IsNoetherianRing R'] [IsDomain R'] [AddCommGroup N] [Module R' N]
    [Module.Finite R' N] [Module k N] [IsScalarTower k R' N]
    [IsAdicComplete (maximalIdeal R') R'] (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]


set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem originalFixedPhiOnTwoGivenNCCRs53
    (φ : Stable R M ≃ₐ[k] Stable R' N)
    (aAR : A.ARAt A.model) (aLD : A.stacksAt)
    (bAR : B.ARAt B.model) (bLD : B.stacksAt)
    (s t : (balanced ((C R M).data k)).Choice) (r v : (balanced ((C R' N).data k)).Choice)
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
      A.pack.chart.phiStar B.pack.chart φ 3 '' nativeStableK53 A aAR aLD s t =
        nativeStableK53 B bAR bLD r v := by
  letI := A.active
  letI := B.active
  let cA := literalOneSideComparisons53 A FA bclA LA boothA perA
  let cB := literalOneSideComparisons53 B FB bclB LB boothB perB
  let W := (C R M).data k
  let V := (C R' N).data k
  let P := (nativeWordPack53 A).chart
  let Q := (nativeWordPack53 B).chart
  let F := A.pack.chart
  let H := B.pack.chart
  let α := (actual (T:=R) (M:=M) k).symm
  let β := (actual (T:=R') (M:=N) k).symm
  let θ := (α.trans φ).trans β.symm
  let p := nativeCoefficients53 A A.model aAR aLD s
  let q := nativeCoefficients53 B B.model bAR bLD r
  let X := P.canonicalCyclic (-(p.cycle t))
  let Y := Q.canonicalCyclic (-(q.cycle v))
  have hword : fullOver W V θ ↔ P.phiStar Q θ 3 '' X = Y := by
    let a := A.inputsOfOriginalOnLengths53 iwA cA
    let b := B.inputsOfOriginalOnLengths53 iwB cB
    let aa := NoRollStagePC.threeFromOriginalCoefficient53 W P s p R a roots A.res
    let bb := NoRollStagePC.threeFromOriginalCoefficient53 V Q r q R' b roots B.res
    have nativeEnv : HasEnvelope (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary :=
      sameNativeLiteratureEnv53 (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary cos
    have env : HasEnvelope aa.M aa.m := nativeEnv
    exact (full_iff_window W V θ aa bb roots R A.res env).trans
      ((SignedCriterionPC.window_iff_sameSignedLine W V P Q θ s r p q t v).trans
        ((P.phiStar_orbit Q θ (-(p.cycle t)) (-(q.cycle v))).symm))
  have hstable := twoMarkedImages53 P Q F H α φ β 3 X Y
  constructor
  · rintro ⟨z,hz⟩
    apply hstable.mpr
    apply hword.mp
    refine ⟨z, fun x => β.injective ?_⟩
    exact (hz x).trans (β.apply_symm_apply (φ (α (fullH0 W x)))).symm
  · intro hK
    obtain ⟨z,hz⟩ := hword.mpr (hstable.mp hK)
    refine ⟨z, fun x => ?_⟩
    exact (congrArg β (hz x)).trans (β.apply_symm_apply (φ (α (fullH0 W x))))

#check @originalFixedPhiOnTwoGivenNCCRs53
#print axioms nativeStableKIndependent53
#print axioms originalFixedPhiOnTwoGivenNCCRs53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end