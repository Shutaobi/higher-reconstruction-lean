import HigherReconstruction.DiagonalBRTVSYStalkStageAction

/-!
# The actual normalized exterior coface in arity one, with varying target

The source has exactly one reduced letter before taking the coface.
The target carrier is any literal stage, equipped with its recursively
transported action. No finiteness assumption on this target is needed.

The baseline signs are (-,+,-). The actual degree-minus-one coface
at target stage two has signs (+,-,+) and is its negative.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ArityOne

open scoped TensorProduct
open StalkStages (acts acts_scalar)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev Input (M N : Coh R) (t : ℕ) := stage k M 1 →ₗ[k] stage k N t
abbrev Output (M N : Coh R) (t : ℕ) := stage k M 2 →ₗ[k] stage k N t

private abbrev Tail (M N : Coh R) (t : ℕ) := stage k M 0 →ₗ[k] stage k N t

private def word (M : Coh R) : R →ₗ[k] stage k M 0 →ₗ[k] stage k M 1 :=
  (TensorProduct.mk k (Reduced k R) (stage k M 0)).comp
    (LinearMap.range (Algebra.linearMap k R)).mkQ

private theorem word_unit (M : Coh R) (c : k) :
    word k M (algebraMap k R c) = 0 := by
  have h : letter k (algebraMap k R c) = 0 :=
    (Submodule.Quotient.mk_eq_zero (LinearMap.range (Algebra.linearMap k R))).mpr
      (LinearMap.mem_range.mpr ⟨c, rfl⟩)
  change TensorProduct.mk k (Reduced k R) (stage k M 0) (letter k (algebraMap k R c)) = 0
  rw [h, map_zero]

variable (t : ℕ)

private def rawAt (g : Input k M N t) (r a : R) : Tail k M N t :=
  -((acts k N t r).comp (g.comp (word k M a))) +
    g.comp (word k M (r*a)) - (g.comp (word k M r)).comp (action k M a)

private theorem rawAt_apply (g : Input k M N t) (r a : R) (x : stage k M 0) :
    rawAt k t g r a x =
      -(acts k N t r (g (word k M a x))) +
        g (word k M (r*a) x) - g (word k M r (action k M a x)) := rfl

private def raw (g : Input k M N t) : R →ₗ[k] R →ₗ[k] Tail k M N t := by
  refine LinearMap.mk₂ k (rawAt k t g) ?_ ?_ ?_ ?_
  · intro r s a
    apply LinearMap.ext
    intro x
    simp only [rawAt_apply, add_mul, map_add, LinearMap.add_apply]
    abel
  · intro c r a
    apply LinearMap.ext
    intro x
    have hr : (c • r)*a = c • (r*a) := by simp only [Algebra.smul_def, mul_assoc]
    simp only [rawAt_apply, hr, map_smul, LinearMap.smul_apply, smul_neg, smul_add, smul_sub]
  · intro r a b
    apply LinearMap.ext
    intro x
    simp only [rawAt_apply, mul_add, map_add, LinearMap.add_apply]
    abel
  · intro c r a
    apply LinearMap.ext
    intro x
    have hr : r*(c • a) = c • (r*a) := by
      simp only [Algebra.smul_def]
      exact mul_left_comm r (algebraMap k R c) a
    simp only [rawAt_apply, hr, map_smul, LinearMap.smul_apply, smul_neg, smul_add, smul_sub]

private theorem raw_pure (g : Input k M N t) (r a : R) (x : stage k M 0) :
    raw k t g r a x =
      -(acts k N t r (g (letter k a ⊗ₜ[k] x))) +
        g (letter k (r*a) ⊗ₜ[k] x) - g (letter k r ⊗ₜ[k] action k M a x) := rfl

theorem kills_first (g : Input k M N t) (c : k) :
    raw k t g (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro a
  apply LinearMap.ext
  intro x
  change rawAt k t g (algebraMap k R c) a x = 0
  have hr : (algebraMap k R c)*a = c • a := (Algebra.smul_def c a).symm
  simp only [rawAt_apply, acts_scalar, hr, map_smul, LinearMap.smul_apply,
    word_unit, LinearMap.zero_apply, map_zero, sub_zero, neg_add_cancel]

theorem kills_second (g : Input k M N t) (r : R) (c : k) :
    raw k t g r (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro x
  change rawAt k t g r (algebraMap k R c) x = 0
  have hr : r * algebraMap k R c = c • r :=
    (mul_comm r (algebraMap k R c)).trans (Algebra.smul_def c r).symm
  have hx : action k M (algebraMap k R c) x = c • x := rfl
  simp only [rawAt_apply, hr, hx, word_unit, LinearMap.zero_apply,
    map_zero, neg_zero, zero_add, map_smul, LinearMap.smul_apply, sub_self]

private abbrev q (R : Type u) [CommRing R] [Algebra k R] : Submodule k R :=
  LinearMap.range (Algebra.linearMap k R)

private def firstReduced (g : Input k M N t) : Reduced k R →ₗ[k] R →ₗ[k] Tail k M N t :=
  (q k R).liftQ (R₂:=k) (M₂:=R →ₗ[k] Tail k M N t) (τ₁₂:=RingHom.id k) (raw k t g) (by
    intro r hr
    obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hr
    exact (LinearMap.mem_ker (f:=raw k t g)).mpr (kills_first k t g c))

private theorem firstReduced_pure (g : Input k M N t) (r : R) :
    firstReduced k t g (letter k r) = raw k t g r := rfl

private theorem firstReduced_second_unit (g : Input k M N t) (c : k) :
    (firstReduced k t g).flip (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
  change (firstReduced k t g).flip (algebraMap k R c) (letter k r) = 0
  rw [LinearMap.flip_apply, firstReduced_pure]
  exact kills_second k t g r c

private def twiceReducedFlip (g : Input k M N t) :
    Reduced k R →ₗ[k] Reduced k R →ₗ[k] Tail k M N t :=
  (q k R).liftQ (R₂:=k) (M₂:=Reduced k R →ₗ[k] Tail k M N t) (τ₁₂:=RingHom.id k)
    (firstReduced k t g).flip (by
      intro r hr
      obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hr
      exact (LinearMap.mem_ker (f:=(firstReduced k t g).flip)).mpr
        (firstReduced_second_unit k t g c))

private def twiceReduced (g : Input k M N t) :
    Reduced k R →ₗ[k] Reduced k R →ₗ[k] Tail k M N t :=
  (twiceReducedFlip k t g).flip

private theorem twiceReduced_pure (g : Input k M N t) (r a : R) :
    twiceReduced k t g (letter k r) (letter k a) = raw k t g r a := rfl

private def inner (g : Input k M N t) :
    Reduced k R →ₗ[k] stage k M 1 →ₗ[k] stage k N t :=
  (TensorProduct.uncurry k (Reduced k R) (stage k M 0) (stage k N t)).comp
    (twiceReduced k t g)

private def differential (g : Input k M N t) : Output k M N t :=
  TensorProduct.lift (R:=k) (R₂:=k) (M:=Reduced k R) (N:=stage k M 1)
    (P₂:=stage k N t) (σ₁₂:=RingHom.id k) (inner k t g)

private theorem differential_pure (g : Input k M N t) (r a : R) (x : stage k M 0) :
    differential k t g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
      -(acts k N t r (g (letter k a ⊗ₜ[k] x))) +
        g (letter k (r*a) ⊗ₜ[k] x) - g (letter k r ⊗ₜ[k] action k M a x) := by
  calc
    differential k t g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
        inner k t g (letter k r) (letter k a ⊗ₜ[k] x) :=
      TensorProduct.lift.tmul (f':=inner k t g) (letter k r) (letter k a ⊗ₜ[k] x)
    _ = twiceReduced k t g (letter k r) (letter k a) x :=
      TensorProduct.uncurry_apply (twiceReduced k t g (letter k r)) (letter k a) x
    _ = raw k t g r a x :=
      congrArg (fun F : Tail k M N t => F x) (twiceReduced_pure k t g r a)
    _ = _ := raw_pure k t g r a x

/-- Extend equality of output rows from two normalized pure letters. -/
theorem extTwo (F G : Output k M N t)
    (h : ∀ (r a : R) (x : stage k M 0),
      F (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
        G (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x))) : F = G := by
  refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 1) ?_
  intro b y
  obtain ⟨r, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective b
  let j : stage k M 1 →ₗ[k] stage k M 2 :=
    TensorProduct.mk k (Reduced k R) (stage k M 1) (letter k r)
  have e : F.comp j = G.comp j := by
    refine TensorProduct.ext' (M:=Reduced k R) (N:=stage k M 0) ?_
    intro a x
    obtain ⟨s, rfl⟩ := (LinearMap.range (Algebra.linearMap k R)).mkQ_surjective a
    exact h r s x
  exact LinearMap.congr_fun e y

/-- The whole normalized exterior operator with signs (-,+,-),
linear in every arbitrary input cochain. -/
def baseline : Input k M N t →ₗ[k] Output k M N t where
  toFun := differential k t
  map_add' g h := by
    refine extTwo k t _ _ ?_
    intro r a x
    simp only [differential_pure, LinearMap.add_apply, map_add]
    abel
  map_smul' c g := by
    refine extTwo k t _ _ ?_
    intro r a x
    simp only [differential_pure, LinearMap.smul_apply, map_smul, smul_neg, smul_add,
      smul_sub, RingHom.id_apply]

theorem baseline_pure (g : Input k M N t) (r a : R) (x : stage k M 0) :
    baseline k t g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
      -(acts k N t r (g (letter k a ⊗ₜ[k] x))) +
        g (letter k (r*a) ⊗ₜ[k] x) - g (letter k r ⊗ₜ[k] action k M a x) :=
  differential_pure k t g r a x

/-- Filtration one at target stage two has total degree minus one,
so the signed exterior coface has signs (+,-,+). -/
def negativeTwo : Input k M N 2 →ₗ[k] Output k M N 2 :=
  -(baseline k 2)

theorem negativeTwo_pure (g : Input k M N 2) (r a : R) (x : stage k M 0) :
    negativeTwo k g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x)) =
      acts k N 2 r (g (letter k a ⊗ₜ[k] x)) -
        g (letter k (r*a) ⊗ₜ[k] x) + g (letter k r ⊗ₜ[k] action k M a x) := by
  change -(baseline k 2 g (letter k r ⊗ₜ[k] (letter k a ⊗ₜ[k] x))) = _
  rw [baseline_pure]
  abel

#print axioms kills_first
#print axioms kills_second
#print axioms baseline
#print axioms baseline_pure
#print axioms negativeTwo_pure

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.ArityOne
end
