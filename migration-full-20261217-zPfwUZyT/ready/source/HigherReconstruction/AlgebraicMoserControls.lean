import HigherReconstruction.AlgebraicMoserOrbit

/-!
# Negative controls for the alternative finite-jet argument

These are actual linear actions over k. They demonstrate that constant
orbit dimension alone is not enough, and that on a pencil with equal
endpoint images the rank can drop away from those endpoints.
-/

noncomputable section
namespace HigherReconstruction.Moser.Algebraic.Controls

open LinearMap
variable {k : Type*} [Field k]

def scale (a : kˣ) (v : k × k) : k × k := ((a : k) * v.1, v.2)

def scaleAction (k : Type*) [Field k] : MulAction kˣ (k × k) where
  smul := scale
  one_smul v := by
    change scale 1 v = v
    apply Prod.ext <;> simp [scale]
  mul_smul a b v := by
    change scale (a*b) v = scale a (scale b v)
    simp [scale, mul_assoc]

/-- At the identity the infinitesimal scale acts on the first coordinate. -/
def tangent (k : Type*) [Field k] : k →ₗ[k] ((k × k) →ₗ[k] (k × k)) :=
  (LinearMap.id : k →ₗ[k] k).smulRight
    ((LinearMap.inl k k k).comp (LinearMap.fst k k k))

def axis (k : Type*) [Field k] : Submodule k (k × k) :=
  LinearMap.range (LinearMap.inl k k k)

theorem axis_one : Module.finrank k (axis k) = 1 := by
  let e := LinearEquiv.ofInjective (LinearMap.inl k k k) (fun x y h =>
    congrArg Prod.fst h)
  exact e.finrank_eq.symm.trans (Module.finrank_self k)

theorem constant_rank (t : k) :
    LinearMap.range ((tangent k).flip (1,t)) = axis k := by
  have e : (tangent k).flip (1,t) = LinearMap.inl k k k := by
    apply LinearMap.ext
    intro a
    change (a * 1, a * 0) = (a,0)
    simp
  rw [e]
  rfl

theorem no_velocity : (0,1) ∉ axis k := by
  rintro ⟨a, he⟩
  exact zero_ne_one (congrArg Prod.snd he)

theorem separate_orbits : ¬ ∃ a : kˣ, scale a (1,0) = (1,1) := by
  rintro ⟨a, ha⟩
  exact zero_ne_one (congrArg Prod.snd ha)

/-- Rank 1 at every t, although the endpoints cannot be in one orbit. -/
theorem constant_rank_not_enough :
    (∀ t : k, Module.finrank k (LinearMap.range ((tangent k).flip (1,t))) = 1) ∧
    (0,1) ∉ axis k ∧ ¬ ∃ a : kˣ, scale a (1,0) = (1,1) := by
  exact ⟨fun t => (congrArg (fun S : Submodule k (k × k) => Module.finrank k S)
    (constant_rank t)).trans axis_one, no_velocity, separate_orbits⟩

/-- For U(t)=(1+t,0), rank drops only where the orbit reaches 0. -/
theorem scalar_pencil_drop (t : k) :
    (t = -1 → LinearMap.range ((tangent k).flip (1+t,0)) = ⊥) ∧
    (t ≠ -1 → LinearMap.range ((tangent k).flip (1+t,0)) = axis k) := by
  constructor
  · intro ht
    rw [ht, add_neg_cancel, ← show (0 : k × k) = (0,0) from rfl, map_zero, LinearMap.range_zero]
  · intro ht
    have hn : 1 + t ≠ 0 := fun h => ht (eq_neg_of_add_eq_zero_left ((add_comm t 1).trans h))
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨a * (1+t), ?_⟩
      change (a * (1+t),0) = (a * (1+t), a * 0)
      simp
    · rintro ⟨a,rfl⟩
      refine ⟨a / (1+t), ?_⟩
      change (a / (1+t) * (1+t), a / (1+t) * 0) = (a,0)
      rw [div_mul_cancel₀ _ hn, mul_zero]

#print axioms constant_rank_not_enough
#print axioms scalar_pencil_drop

end HigherReconstruction.Moser.Algebraic.Controls

