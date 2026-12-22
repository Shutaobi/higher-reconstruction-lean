import HigherReconstruction.GZJetPathAlgebra
import HigherReconstruction.CompletedPathProduct

/-! The actual native length-one product at a surviving short
path depends only on surviving short-path coefficients of its two
inputs. Each summand uses its own composable prefix and suffix. -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open scoped Classical
variable {k J : Type} [Field k] (q : GradedQuiver (Option Unit) J)

local notation "L" => (pathLength (q:=q))
local notation "Jet₁" => (JetQuotient.Jet L k 1)
local notation "ext₁" => (JetQuotient.extension L 1)
local notation "mul₁" => (JetQuotient.jetProduct L (zeroBilin (k:=k) (q:=q)) 1)

private theorem nativeFirst_full_extension_congr_of_avoids
    (x y : Jet₁)
    (h : ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → x p = y p)
    (v : Option Unit) (s : List J) (hs : s.length ≤ 1)
    (ha : CompletedPathProduct.Avoid q none v s) :
    full q (extendLinear 0 (ext₁ x)) v s = full q (extendLinear 0 (ext₁ y)) v s := by
  unfold full
  by_cases hc : q.Composable v s
  · rw [dif_pos hc, dif_pos hc]
    let p : q.Path := ⟨v,s,hc⟩
    change extendLinear 0 (ext₁ x) p = extendLinear 0 (ext₁ y) p
    by_cases hd : degree (Option Unit) J q p = 0
    · change (if d : degree (Option Unit) J q p = 0 then ext₁ x ⟨p,d⟩ else 0) =
        (if d : degree (Option Unit) J q p = 0 then ext₁ y ⟨p,d⟩ else 0)
      rw [dif_pos hd, dif_pos hd]
      let u : PathDegree q 0 := ⟨p,hd⟩
      have hl : L u ≤ 1 := hs
      have hn : ¬ q.Visits none p := (CompletedPathProduct.avoids_not_visits q none p).mp ha
      change (if h' : L u ≤ 1 then x ⟨u,h'⟩ else 0) =
        (if h' : L u ≤ 1 then y ⟨u,h'⟩ else 0)
      rw [dif_pos hl, dif_pos hl]
      exact h ⟨u,hl⟩ hn
    · rw [extend_homogeneous 0 _ p hd, extend_homogeneous 0 _ p hd]
  · rw [dif_neg hc, dif_neg hc]

theorem originalNativeFirstJet_mul_congr_on_surviving
    (x x' y y' : Jet₁)
    (hx : ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → x p = x' p)
    (hy : ∀ p : JetQuotient.Short L 1, ¬ q.Visits none p.val.val → y p = y' p)
    (p : JetQuotient.Short L 1) (hp : ¬ q.Visits none p.val.val) :
    mul₁ x y p = mul₁ x' y' p := by
  change CompletedPathProduct.mul q (full q (extendLinear 0 (ext₁ x)))
    (full q (extendLinear 0 (ext₁ y))) p.val.val.start p.val.val.arrows =
    CompletedPathProduct.mul q (full q (extendLinear 0 (ext₁ x')))
      (full q (extendLinear 0 (ext₁ y'))) p.val.val.start p.val.val.arrows
  apply CompletedPathProduct.sumCuts_congr
  intro l r hsplit
  have hlen : l.length + r.length ≤ 1 := by
    rw [← List.length_append, hsplit]
    exact p.property
  have ha : CompletedPathProduct.Avoid q none p.val.val.start (l ++ r) := by
    rw [hsplit]
    exact (CompletedPathProduct.avoids_not_visits q none p.val.val).mpr hp
  obtain ⟨hl,hr⟩ := (CompletedPathProduct.avoid_append q none p.val.val.start l r).mp ha
  exact congrArg₂ (fun a b : k => a * b)
    (nativeFirst_full_extension_congr_of_avoids q x x' hx _ l (by omega) hl)
    (nativeFirst_full_extension_congr_of_avoids q y y' hy _ r (by omega) hr)

#print axioms originalNativeFirstJet_mul_congr_on_surviving
end HigherReconstruction.PCDual.GZ.Literal
