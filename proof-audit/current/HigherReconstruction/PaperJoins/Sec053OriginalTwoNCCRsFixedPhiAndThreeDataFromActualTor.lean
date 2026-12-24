import HigherReconstruction.PaperJoins.Sec053SameThreeFromOriginalTor
import HigherReconstruction.PaperJoins.Sec053OriginalGeometricFixedPhiIntegrated

noncomputable section
namespace HigherReconstruction.OriginalFiniteTorPC
open HHPrimitive HHBarMap HHBarMap.DGSide PeifferBar.Adjoined
universe u
variable (T : Type u) [CommRing T] [IsNoetherianRing T]
    {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] [Algebra T Λ]
    [Module.Finite T Λ]
    (W : HAdjoin.Data k Λ) [Nontrivial W.words.fragment.H0]
    (h : HHSemi.Presents (presentation W))

/-- This is exactly the type of Booth324OriginalComparison.tor_compare,
factored over a symbolic original presentation before specialization.
No corner condition, finiteness result, period or geometry is another input. -/
def TorRead : Prop :=
  ∀ n : ℕ, let j : ℤ := -(n : ℤ) - 2
    letI := h.leftModule j
    ∃ e : torGroup T (finiteLeft T W.words) (finiteRight T W.words) (n+1)
          ≃+ HHSemi.Cohom (presentation W) j,
      ∀ (r : T) x, e (r • x) = W.words.fragment.q (algebraMap T Λ r) • e x

theorem comparisonOfTorRead
    (hc : Function.Bijective (scalarCorner T W.words))
    (tor : TorRead T W h) : Booth324OriginalComparison T W h :=
  ⟨hc,tor⟩

end HigherReconstruction.OriginalFiniteTorPC
end

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
open HHPrimitive HHPrimitive.COS HHPrimitive.COS.OriginalZeroIngress
open HHPrimitive.COS.OneObjectSigns
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition
open FiniteQuotient.Recognition.Periodic D5Contact.Formal.Geometry IsLocalRing
open ResidueDual ResidueDual.Series PeifferLinear PeifferBridge TwoTerm
open NCCR NCCR.IW HHArityCone HHBarMap HHBarMap.DGSide Periodic
open MinimalIngress HigherReconstruction.OriginalFiniteTorPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u

variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
    (A : Order k R M)
    [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
    [IsScalarTower A.S R M] [IsScalarTower k A.S M]

/-- Exactly the transfer constructed by the original one-side
comparison, before selecting any singularity comparison or period. -/
def literalTransferWithoutGeometry53
    (F : letI := A.active; Anchor.Local.Fibre
      (originalPeifferCoordinates51 ((C R M).data k))) :
    letI := A.active; NCCR.Transfer (presentation ((C R M).data k)) := by
  letI := A.active
  let W := (C R M).data k
  exact ⟨F.frame.I, originalPeifferMinimal51 W F, originalPeifferTransition51 W F,
    originalPeifferTotalQi51 W F, F.minimal.unary, originalPeifferZeroCoordinates51 W F⟩

/-- The selected actual fibre supplies the same minimal transfer before any
geometric comparison. This opaque proposition avoids unfolding the Tor
module and both HHSemi presentations in the public terminal's binders. -/
def actualTorReadAtFibre53
    (F : letI := A.active; Anchor.Local.Fibre
      (originalPeifferCoordinates51 ((C R M).data k))) : Prop := by
  letI := A.active
  exact TorRead R ((C R M).data k) (literalTransferWithoutGeometry53 A F).pres

omit [IsAdicComplete (maximalIdeal R) R] [Algebra k A.S] [Module A.S M]
    [IsScalarTower k A.S R] [IsScalarTower A.S R M] [IsScalarTower k A.S M] in
theorem actualTorComparisonAtFibre53
    (F : letI := A.active; Anchor.Local.Fibre
      (originalPeifferCoordinates51 ((C R M).data k)))
    (r : actualTorReadAtFibre53 A F) :
    letI := A.active
    Booth324OriginalComparison R ((C R M).data k)
      (literalTransferWithoutGeometry53 A F).pres := by
  letI := A.active
  exact comparisonOfTorRead R ((C R M).data k)
    (literalTransferWithoutGeometry53 A F).pres
    (scalarCorner_bijective_of_actual_split R (C R M)) r

/-- Same algebraic two-marking identity as the original fixed-phi proof.
Keeping the four parameters symbolic avoids defeq reduction of the
actual local chart in the terminal's image-set manipulation. -/
private theorem markedImageSquareForTor53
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
  change _ ↔ _
  rw [← inj, P.phiStar_image F H α φ n X, P.phiStar_image Q H θ β n X, sq]


variable {R' N : Type u} [CommRing R'] [Algebra k R']
    [IsLocalRing R'] [IsNoetherianRing R'] [IsDomain R']
    [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module k N]
    [IsScalarTower k R' N] [IsAdicComplete (maximalIdeal R') R']
    (B : Order k R' N)
    [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S R']
    [IsScalarTower B.S R' N] [IsScalarTower k B.S N]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
set_option synthInstance.maxHeartbeats 220000 in
theorem originalFixedPhiOnTwoGivenNCCRsFromTor53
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
    (torA : actualTorReadAtFibre53 A FA)
    (torB : actualTorReadAtFibre53 B FB)
    (cos : letI := A.active
           ordinaryCOSForSameModel43 (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary) :
    (∃ z : Zigzag (full ((C R M).data k)) (full ((C R' N).data k)),
      ∀ x, (actual (T:=R') (M:=N) k).symm (fullH0 ((C R' N).data k) (z.equiv 0 x)) =
        φ ((actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))) ↔
      A.pack.chart.phiStar B.pack.chart φ 3 '' nativeStableK53 A aAR aLD s t =
        nativeStableK53 B bAR bLD r v := by
  letI := A.active
  letI := B.active
  let trA := literalTransferWithoutGeometry53 A FA
  let trB := literalTransferWithoutGeometry53 B FB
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
    have ba : Booth324OriginalComparison R W trA.pres :=
      actualTorComparisonAtFibre53 A FA torA
    have bb' : Booth324OriginalComparison R' V trB.pres :=
      actualTorComparisonAtFibre53 B FB torB
    let cyA := NCCR.right_cy R k (Module.End R (R × M)) A.hull.E A.hull.seed
      A.res (NCCR.IW.matlis A.third iwA)
    let cyB := NCCR.right_cy R' k (Module.End R' (R' × N)) B.hull.E B.hull.seed
      B.res (NCCR.IW.matlis B.third iwB)
    let aa := sameThreeFromOriginalTor R W trA bclA A.high cyA roots A.res P s p ba
    let bb := sameThreeFromOriginalTor R' V trB bclB B.high cyB roots B.res Q r q bb'
    have nativeEnv : HasEnvelope (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary := by
      obtain ⟨U,BU,rho,adj,mate,uq⟩ := cos
      obtain ⟨V',r',ev,reads,qr⟩ :=
        originalCOS35OfOrdinaryNormalizedAdjunction43
          (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary
          U BU rho adj mate uq
      exact hasEnvelope_of_COS35_sameModel43
        (originalPeifferMinimal51 ((C R M).data k) FA) FA.minimal.unary V' r' ev reads qr
    have env : HasEnvelope aa.M aa.m := nativeEnv
    exact (full_iff_window W V θ aa bb roots R A.res env).trans
      ((SignedCriterionPC.window_iff_sameSignedLine W V P Q θ s r p q t v).trans
        ((P.phiStar_orbit Q θ (-(p.cycle t)) (-(q.cycle v))).symm))
  have hstable := markedImageSquareForTor53 P Q F H α φ β 3 X Y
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

#print axioms originalFixedPhiOnTwoGivenNCCRsFromTor53
end HigherReconstruction.PeifferBar.Adjoined.Modifying.Order.NoRollPC
end
