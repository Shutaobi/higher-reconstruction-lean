import HigherReconstruction.PeifferBridge

/-! ## Exactly the balancing relations

This is the additive presentation step of §5.4, prior to the calculation
with the balanced model. W and V denote the untruncated terms of degrees
−1 and −2. The input records the word generators and the signed degree
−2 differential, not a tensor identification. -/
namespace HigherReconstruction

structure WordPresentation (Λ W V D : Type*) [Ring Λ] [AddCommGroup W]
    [AddCommGroup V] [AddCommGroup D] (e : Λ) where
  word : Λ → Λ → W
  doubleWord : Λ → Λ → Λ → V
  d : V →+ W
  π : W →+ D
  onto : Function.Surjective π
  truncation : ∀ w, π w = 0 ↔ ∃ v, d v = w
  span1 : ∀ P : W → Prop, P 0 →
    (∀ x y, x * e = x → e * y = y → P (word x y)) →
    (∀ u v, P u → P v → P (u + v)) → ∀ w, P w
  span2 : ∀ P : V → Prop, P 0 →
    (∀ x a y, x * e = x → e * a = a → a * e = a → e * y = y →
      P (doubleWord x a y)) →
    (∀ u v, P u → P v → P (u + v)) → ∀ w, P w
  differential : ∀ x a y, x * e = x → e * a = a → a * e = a → e * y = y →
    d (doubleWord x a y) = word (x*a) y - word x (a*y)

namespace WordPresentation

variable {Λ W V D H : Type*} [Ring Λ] [AddCommGroup W] [AddCommGroup V]
  [AddCommGroup D] [AddCommGroup H] {e : Λ} (P : WordPresentation Λ W V D e)

def Balanced (f : W →+ H) : Prop :=
  ∀ x a y, x * e = x → e * a = a → a * e = a → e * y = y →
    f (P.word (x*a) y) = f (P.word x (a*y))

theorem kills_iff (f : W →+ H) :
    (∀ w, P.π w = 0 → f w = 0) ↔ P.Balanced f := by
  constructor
  · intro h x a y hx ha ha' hy
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact h _ ((P.truncation _).mpr
      ⟨P.doubleWord x a y, P.differential x a y hx ha ha' hy⟩)
  · intro h w hw
    obtain ⟨v, rfl⟩ := (P.truncation w).mp hw
    refine P.span2 (fun z => f (P.d z) = 0) (by simp) ?_ ?_ v
    · intro x a y hx ha ha' hy
      rw [P.differential x a y hx ha ha' hy, map_sub, h x a y hx ha ha' hy, sub_self]
    · intro u v hu hv
      rw [map_add, map_add, hu, hv, add_zero]

theorem projection_balanced : P.Balanced P.π :=
  (P.kills_iff P.π).mp (fun _ h => h)

/-- The quotient by boundaries has precisely the balancing universal
property for additive maps out of the ordinary degree −1 term. -/
theorem descends_iff (f : W →+ H) :
    (∃! g : D →+ H, g.comp P.π = f) ↔ P.Balanced f := by
  rw [← P.kills_iff]
  constructor
  · rintro ⟨g, rfl, _⟩ w hw
    rw [AddMonoidHom.comp_apply, hw, map_zero]
  · intro hf
    obtain ⟨s, hs⟩ := P.onto.hasRightInverse
    have eq_f : ∀ u v, P.π u = P.π v → f u = f v := by
      intro u v h
      apply sub_eq_zero.mp
      rw [← map_sub]
      exact hf _ (by rw [map_sub, h, sub_self])
    let g : D →+ H :=
      { toFun := fun u => f (s u)
        map_zero' := hf _ (hs 0)
        map_add' := by
          intro u v
          rw [← map_add]
          exact eq_f _ _ (by rw [map_add, hs, hs, hs]) }
    have hg : g.comp P.π = f := by
      apply AddMonoidHom.ext
      intro w
      exact eq_f (s (P.π w)) w (hs (P.π w))
    refine ⟨g, hg, ?_⟩
    intro g' hg'
    apply AddMonoidHom.ext
    intro u
    obtain ⟨w, rfl⟩ := P.onto u
    exact DFunLike.congr_fun (hg'.trans hg.symm) w

/-- Degree-zero actions and multiplication on single words suffice;
the balancing field is a theorem. -/
def asBalanced (act : Actions Λ D) (bd : D →+ Λ)
    (mult : ∀ x y, x*e=x → e*y=y → bd (P.π (P.word x y)) = x*y)
    (left : ∀ z x y, x*e=x → e*y=y →
      act.L z (P.π (P.word x y)) = P.π (P.word (z*x) y))
    (right : ∀ z x y, x*e=x → e*y=y →
      act.R z (P.π (P.word x y)) = P.π (P.word x (y*z))) :
    BalancedModel act bd e where
  tensor x y := P.π (P.word x y)
  span R hzero hword hadd u := by
    obtain ⟨w, rfl⟩ := P.onto u
    refine P.span1 (fun w => R (P.π w)) (by change R (P.π 0); rw [map_zero]; exact hzero)
      hword ?_ w
    intro x y hx hy
    rw [map_add]
    exact hadd _ _ hx hy
  mult := mult
  left := left
  right := right
  balance := P.projection_balanced

end WordPresentation
end HigherReconstruction

#print axioms HigherReconstruction.WordPresentation.descends_iff
#print axioms HigherReconstruction.WordPresentation.asBalanced
