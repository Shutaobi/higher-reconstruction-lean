import HigherReconstruction.PaperJoins.Sec053SignedWindowCriterion
import HigherReconstruction.HHRebaseThree

noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.SignedCriterionPC
open HHPrimitive HHBarMap HHArityCone
open HHPrimitive.COS HHPrimitive.Rebase
open PeifferLinear PeifferBridge ResidueDual ResidueDual.Series
attribute [local instance] Series.isLocal Series.isNoetherian

universe u

namespace FirstSection53
variable {k R S L T I J : Type u} [Field k] [Ring R] [Algebra k R] [Ring S] [Algebra k S]
  [Ring L] [Algebra k L] [Ring T] [Algebra k T]
  {U : Model k I R} {V : Model k J S}

-- Keep both *specified* presentations as explicit arguments throughout:
-- an elaborator must not try to recover P₁ or P₂ by inverting 'truncated'.
def Conclusion (θ : R ≃ₐ[k] S) (P₁ : DGSide U L) (P₂ : DGSide V T)
    (a : ThreeData P₁) (b : ThreeData P₂) : Prop :=
  Rebase.Matches θ P₁ P₂ 3 ∧
  ∃ z : Zigzag (truncated P₁ ((2:ℤ)-3)) (truncated P₂ ((2:ℤ)-3)),
    Reads (P₁:=P₁) (P₂:=P₂) θ (dgCutoff 3 (by decide)) z ∧
    (∃ f : Rebase.Arrow (Cut.model a.M a.m (suspendedCutoff 3 (by decide)))
        (Cut.model b.M b.m (suspendedCutoff 3 (by decide))), COS.Represents (P₁:=P₁) (P₂:=P₂) a.t b.t a.qi b.qi a.m b.m
      3 (by decide) z f) ∧
    ∀ f : Rebase.Arrow (Cut.model a.M a.m (suspendedCutoff 3 (by decide)))
        (Cut.model b.M b.m (suspendedCutoff 3 (by decide))), COS.Represents (P₁:=P₁) (P₂:=P₂) a.t b.t a.qi b.qi a.m b.m
      3 (by decide) z f →
      Realizes θ (Cut.model a.M a.m (suspendedCutoff 3 (by decide)))
        (Cut.model b.M b.m (suspendedCutoff 3 (by decide))) f.f ∧
      Rebase.Extension θ a.m b.m (suspendedCutoff 3 (by decide)) f

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1800000 in
theorem ofCut (θ : R ≃ₐ[k] S) (P₁ : DGSide U L) (P₂ : DGSide V T)
    (a : ThreeData P₁) (b : ThreeData P₂) (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
    [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
    [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (cut : CutOver θ P₁ P₂ (dgCutoff 3 (by decide))) :
    Conclusion θ P₁ P₂ a b := by
  obtain ⟨z,hz⟩ := cut
  refine ⟨Rebase.matches_delta θ P₁ P₂ a.delta b.delta, z, hz,
    representative (P₁:=P₁) (P₂:=P₂) a.t b.t a.qi b.qi a.m b.m 3 (by decide) z, ?_⟩
  intro f hf
  have actual := (representative_label (P₁:=P₁) (P₂:=P₂) θ
    a.t b.t a.qi b.qi a.m b.m 3 (by decide) a.coords b.coords z f hf).mp hz
  refine ⟨actual, ?_⟩
  have hθ := stagePhi_unique θ a.m b.m (suspendedCutoff 3 (by decide))
    a.coords b.coords f hf.2.1 actual
  rw [← hθ]
  exact Rebase.three (P₁:=P₁) (P₂:=P₂) a.t b.t a.qi b.qi a.m b.m
    a.coords b.coords a.fg b.fg a.above b.above roots Z res a.delta b.delta
    f hf.1 hf.2.1

end FirstSection53

variable {k Λ Γ D E : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  [Ring Γ] [Algebra k Γ]
  [Ring D] [Algebra k D] [Algebra (O k) D] [IsScalarTower k (O k) D]
  [Ring E] [Algebra k E] [Algebra (O k) E] [IsScalarTower k (O k) E]

set_option maxRecDepth 6500 in
set_option maxHeartbeats 2600000 in
/-- A fixed ordinary mark, not merely some mark: the signed cyclic condition
produces a path and first-section isomorphism between the given two transfers.
Every representative of this path extends, with all its retained Taylor terms.
No enveloping algebra or comparison of the two top matrices is an input. -/
theorem signedLineToActualFirstExtension53
    (W : HAdjoin.Data k Λ) (V : HAdjoin.Data k Γ)
    [Nontrivial W.words.fragment.H0] [Nontrivial V.words.fragment.H0]
    (P : Parameter k W.words.fragment.H0 D) (Q : Parameter k V.words.fragment.H0 E)
    (θ : W.words.fragment.H0 ≃ₐ[k] V.words.fragment.H0)
    (s : (balanced W).Choice) (r : (balanced V).Choice)
    (p : PeifferBridge.Coefficients (balanced W) s P.actions) (q : PeifferBridge.Coefficients (balanced V) r Q.actions)
    (t : (balanced W).Choice) (v : (balanced V).Choice)
    (a : ThreeData (presentation W)) (b : ThreeData (presentation V))
    (roots : Block.RootCondition k)
    (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z W.words.fragment.H0]
    [IsScalarTower k Z W.words.fragment.H0] [IsNoetherianRing Z]
    [Module.Finite Z W.words.fragment.H0] [IsLocalRing Z]
    [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
    (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
    (line : sameSignedLine W V P Q θ s r p q t v) :
    FirstSection53.Conclusion θ (presentation W) (presentation V) a b := by
  have hw : windowOver W V θ :=
    (window_iff_sameSignedLine W V P Q θ s r p q t v).mpr line
  have cut : CutOver θ (presentation W) (presentation V) (by decide : (-1:ℤ) ≤ 0) :=
    ((tagged W).cut (tagged V) θ (read:=windowH0 W) (read':=windowH0 V)
      (fullH0_natural W) (fullH0_natural V)).mpr hw
  exact FirstSection53.ofCut θ (presentation W) (presentation V) a b roots Z res cut

#print axioms FirstSection53.ofCut
#print axioms signedLineToActualFirstExtension53
end HigherReconstruction.PeifferBar.Adjoined.SignedCriterionPC
end
