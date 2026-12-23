import HigherReconstruction.PaperJoins.Sec043OriginalGoodPathMark
import HigherReconstruction.PaperJoins.Sec043OrdinaryCOS35ToSameNativeUnit
import HigherReconstruction.PaperJoins.Sec043OriginalNegativeLHTransfer
import HigherReconstruction.PaperJoins.Sec043StageFromOriginalTransfer
import HigherReconstruction.PaperJoins.Sec043LiteralGoodRoofFullCritical

/-! Ordinary unital dg determination starting at the two actual good
quotients, not at a chosen cutoff comparison of unrelated minimal models.
No StageData, minimal Model, HasEnvelope, or full extension is received.
The single source-specific COS application acts on the actual model
selected from X by LH; no COS assumption is imposed on Y. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
open HigherReconstruction.BarTriangular HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.HHBarMap.DGSide
open HigherReconstruction.HHPrimitive.COS.OneObjectSigns
universe u
variable {k : Type u} [Field k]

def bareFinitenessAndSimpleBound43 (X : Negative k) (d : ℤ) : Prop :=
  ∀ hx : Nontrivial (H X.D 0),
    letI : Nontrivial X.D.T := originalNontrivial43 X hx
    literalLeftFinite43 X ∧ Intrinsic.Above (originalDGSide X) d

/-- Only two original homogeneous bases and one original ordinary unit are
requested. A two-sided LH contraction and a one-object COS unit are the
named literature inputs, not an extension of f or a dg equivalence X~Y.
The source U is the enveloping dg algebra, not the original Y. -/
def ordinaryCOSForSameModel43 {I R : Type u} [Ring R] [Algebra k R]
    (E : Model k I R) (m : ∀ i, E.m [i] = 0) : Prop :=
  ∃ (U : AlgebraDG k) (BU : HomBasis U) (rho : normalizedRawHom43 BU E)
    (adj : ∀ (V : AlgebraDG k) (BV : HomBasis V),
      StrictDG U.W U.d V.W V.d ≃ normalizedRawHom43 BV E),
    (∀ (V : AlgebraDG k) (BV : HomBasis V) (g : StrictDG U.W U.d V.W V.d) (w : List I),
      BV.ev (((adj V BV) g).val w) = g.alg (BU.ev (rho.val w))) ∧
    (∀ q, Function.Bijective (originalOrdinaryRhoH43 E m U BU rho q))

def bareOriginalPairLiterature43 (X Y : Negative k) : Prop :=
  ∀ (hx : Nontrivial (H X.D 0)) (hy : Nontrivial (H Y.D 0)),
    letI : Nontrivial X.D.T := originalNontrivial43 X hx
    letI : Nontrivial Y.D.T := originalNontrivial43 Y hy
    let BX := HomBasis.choose X.D
    let BY := HomBasis.choose Y.D
    ∃ (FX : Anchor.Local.Fibre (originalLHChart43 X hx BX)),
      Nonempty (Anchor.Local.Fibre (originalLHChart43 Y hy BY)) ∧
      ordinaryCOSForSameModel43 (originalLHMinimal43 X hx BX FX) FX.minimal.unary

def bareFullLayerOnLive43 (X Y : Negative k) (θ : X.Trunc 0 ≃ₐ[k] Y.Trunc 0)
    (i : ℤ) : Prop :=
  ∀ (hx : Nontrivial (H X.D 0)) (hy : Nontrivial (H Y.D 0)),
    letI : Nontrivial X.D.T := originalNontrivial43 X hx
    letI : Nontrivial Y.D.T := originalNontrivial43 Y hy
    layers θ (quotientPresents X (HomBasis.choose X.D)) (quotientPresents Y (HomBasis.choose Y.D)) i

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1800000 in
theorem paperOriginalDgFromItsGoodQuotient43 (X Y : Negative k)
    (d : ℤ) (hd : 2 ≤ d) (f : Zigzag (X.good (2-d)) (Y.good (2-d)))
    (hxFin : bareFinitenessAndSimpleBound43 X d) (hyFin : bareFinitenessAndSimpleBound43 Y d)
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z (X.Trunc 0)]
    [IsScalarTower k Z (X.Trunc 0)] [IsNoetherianRing Z] [Module.Finite Z (X.Trunc 0)]
    [IsLocalRing Z] [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (literature : bareOriginalPairLiterature43 X Y)
    (critical : let θ := originalGoodPathMark43 X Y (2-d) (by omega) f
                originalPairExtMatrix43 X Y θ d ∨ bareFullLayerOnLive43 X Y θ (1-d)) :
    let θ := originalGoodPathMark43 X Y (2-d) (by omega) f
    ∃ q : Zigzag X.D Y.D, (∀ x, baseLabel Y (q.equiv 0 x) = θ (baseLabel X x)) ∧
      ∀ (i : ℤ), 2-d ≤ i → i ≤ 0 → ∀ x : H X.D i,
        f.equiv i ((X.projection (2-d)).onH i x) = (Y.projection (2-d)).onH i (q.equiv i x) := by
  let θ := originalGoodPathMark43 X Y (2-d) (show 2-d ≤ 0 by omega) f
  have hf := originalGoodPathMark43_reads X Y (2-d) (show 2-d ≤ 0 by omega) f
  rcases subsingleton_or_nontrivial (H X.D 0) with hz | hx
  · exact originalZeroZigzagFollowsLiteralGood43 X Y θ hz (2-d) f
  · have hy : Nontrivial (H Y.D 0) := by
      rcases subsingleton_or_nontrivial (H Y.D 0) with h | h
      · obtain ⟨⟨a,b,hab⟩⟩ := hx
        exact (hab ((originalZeroAcross Y X θ.symm h).elim a b)).elim
      · exact h
    letI : Nontrivial X.D.T := originalNontrivial43 X hx
    letI : Nontrivial Y.D.T := originalNontrivial43 Y hy
    let BX := HomBasis.choose X.D
    let BY := HomBasis.choose Y.D
    obtain ⟨FX, ⟨FY⟩, cu⟩ := literature hx hy
    let E := originalLHMinimal43 X hx BX FX
    let F := originalLHMinimal43 Y hy BY FY
    let t : Transition E (originalWordModel X) := originalLHTransition43 X hx BX FX
    let s : Transition F (originalWordModel Y) := originalLHTransition43 Y hy BY FY
    have m : ∀ x, E.m [x] = 0 := FX.minimal.unary
    have n : ∀ y, F.m [y] = 0 := FY.minimal.unary
    have qi : Function.Bijective (Unary.onH (E.d₁_unary (originalWordModel X) t.amap)) :=
      originalLHTotalQi43 X hx BX FX
    have qi' : Function.Bijective (Unary.onH (F.d₁_unary (originalWordModel Y) s.amap)) :=
      originalLHTotalQi43 Y hy BY FY
    let a := stageFromOriginalTransfer43 X t m qi d (hxFin hx).1 (hxFin hx).2
    let b := stageFromOriginalTransfer43 Y s n qi' d (hyFin hy).1 (hyFin hy).2
    obtain ⟨U,BU,ρ,adj,mate,uq⟩ := cu
    obtain ⟨V,ρ',adj',mate',uq'⟩ :=
      originalCOS35OfOrdinaryNormalizedAdjunction43 E m U BU ρ adj mate uq
    have env : HasEnvelope a.M a.m := hasEnvelope_of_COS35_sameModel43 E m V ρ' adj' mate' uq'
    rcases critical with mx | layer
    · have mm := (originalPairExtMatrix_iff_Matches43 X Y θ d (IsLocalRing.maximalIdeal Z)
        (IsLocalRing.maximalIdeal_le_jacobson ⊥) res).mp mx
      exact liftLiteralOriginalQuotients43 X Y θ d hd a b roots Z res env f hf mm
    · exact liftLiteralGoodFromFullCriticalBimodule43 X Y θ d hd a b roots Z res env f hf (layer hx hy)

#print axioms paperOriginalDgFromItsGoodQuotient43
end HigherReconstruction.HHPrimitive.COS.OriginalZeroIngress
end