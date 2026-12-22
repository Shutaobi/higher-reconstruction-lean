import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.Roots

/-!
# An alternative finite-jet Moser step: the algebraic rank calculation

This is not a formalization of the analytic ODE in Theorem 7.2.
Both endpoint tangent images are the subspace E. We construct an
explicit principal open containing 0 and 1: use right inverses of the
two endpoint maps and combine their determinant polynomials.

On that open, adjoining the velocity to the differential adds no
rank. This section is linear algebra over an arbitrary field.
-/

noncomputable section
namespace HigherReconstruction.Moser.Algebraic

open LinearMap Polynomial

variable {k D V : Type*} [Field k] [AddCommGroup D] [Module k D]
  [AddCommGroup V] [Module k V]

def blend (L₀ L₁ : D →ₗ[k] V) (t : k) : D →ₗ[k] V := (1-t) • L₀ + t • L₁

@[simp] theorem blend_zero (L₀ L₁ : D →ₗ[k] V) : blend L₀ L₁ 0 = L₀ := by simp [blend]
@[simp] theorem blend_one (L₀ L₁ : D →ₗ[k] V) : blend L₀ L₁ 1 = L₁ := by simp [blend]

theorem blend_range_le {E : Submodule k V} {L₀ L₁ : D →ₗ[k] V}
    (h₀ : LinearMap.range L₀ ≤ E) (h₁ : LinearMap.range L₁ ≤ E) (t : k) :
    LinearMap.range (blend L₀ L₁ t) ≤ E := by
  rintro _ ⟨x, rfl⟩
  exact E.add_mem (E.smul_mem _ (h₀ (LinearMap.mem_range_self L₀ x)))
    (E.smul_mem _ (h₁ (LinearMap.mem_range_self L₁ x)))

/-- A scalar direction for t and an infinitesimal group direction. -/
def differential (g : V ≃ₗ[k] V) (L : D →ₗ[k] V) (Δ : V) : (D × k) →ₗ[k] V :=
  g.toLinearMap.comp (L.coprod ((LinearMap.id : k →ₗ[k] k).smulRight Δ))

@[simp] theorem differential_apply (g : V ≃ₗ[k] V) (L : D →ₗ[k] V) (Δ : V)
    (D₀ : D) (u : k) : differential g L Δ (D₀, u) = g (L D₀ + u • Δ) := rfl

theorem differential_image {E : Submodule k V} (g : V ≃ₗ[k] V) {L : D →ₗ[k] V}
    {Δ : V} (hr : LinearMap.range L = E) (hΔ : Δ ∈ E) :
    LinearMap.range (differential g L Δ) = E.map g.toLinearMap := by
  have he : LinearMap.range (L.coprod ((LinearMap.id : k →ₗ[k] k).smulRight Δ)) = E := by
    ext x
    constructor
    · rintro ⟨⟨d, u⟩, rfl⟩
      have e : L d ∈ E := hr ▸ LinearMap.mem_range_self L d
      exact E.add_mem e (E.smul_mem u hΔ)
    · intro hx
      rw [← hr] at hx
      obtain ⟨d, rfl⟩ := hx
      exact ⟨(d,0), by simp⟩
  unfold differential
  -- range_comp in mathlib is written with respect to categorical composition.
  rw [LinearMap.range_comp, he]

theorem differential_rank {E : Submodule k V} (g : V ≃ₗ[k] V) {L : D →ₗ[k] V}
    {Δ : V} (hr : LinearMap.range L = E) (hΔ : Δ ∈ E) :
    Module.finrank k (LinearMap.range (differential g L Δ)) = Module.finrank k E := by
  rw [differential_image g hr hΔ, LinearEquiv.finrank_map_eq]

/-- First-order pairs encode addition of the infinitesimal velocity,
rather than postulating the desired rank directly. -/
def liftLinear (M₀ M₁ : V →ₗ[k] V) (x : V × V) : V × V :=
  (M₀ x.1, M₁ x.1 + M₀ x.2)

theorem lift_comp (g : V ≃ₗ[k] V) (d : V →ₗ[k] V) (x : V × V) :
    liftLinear g.toLinearMap 0 (liftLinear LinearMap.id d x) =
      liftLinear g.toLinearMap (g.toLinearMap.comp d) x := by
  apply Prod.ext
  · rfl
  · simp [liftLinear, map_add]

/-- The affine pencil at t+εu, encoded as its two coefficients. -/
def pencil (W V' : V) (t : k) : V := (1-t) • W + t • V'

theorem pencil_affine (W V' : V) (t : k) : pencil W V' t = W + t • (V' - W) := by
  simp [pencil, sub_smul, smul_sub, sub_add_eq_add_sub, one_smul, add_sub_assoc]

theorem diff_formula (g : V ≃ₗ[k] V) (A : D →ₗ[k] (V →ₗ[k] V))
    (W V' : V) (t : k) (d : D) (u : k)
    (L₀ L₁ : D →ₗ[k] V) (h₀ : ∀ a, L₀ a = A a W) (h₁ : ∀ a, L₁ a = A a V') :
    (liftLinear g.toLinearMap 0
      (liftLinear LinearMap.id (A d) (pencil W V' t, u • (V' - W)))).2 =
      differential g (blend L₀ L₁ t) (V' - W) (d,u) := by
  simp [liftLinear, differential, blend, pencil, h₀, h₁, map_add, map_smul]

/-- Choose a polynomial whose nonvanishing certifies a surjective
composition with the chosen split endpoint witness. -/
private theorem determinant_certificate {E : Type*} [AddCommGroup E] [Module k E]
    [FiniteDimensional k E] (L₀ L₁ : D →ₗ[k] E) (S : E →ₗ[k] D) :
    ∃ p : Polynomial k,
      (∀ t, (blend L₀ L₁ t).comp S = LinearMap.id → p.eval t = 1) ∧
      (∀ t, p.eval t ≠ 0 → Function.Surjective (blend L₀ L₁ t)) := by
  let b := Module.finBasis k E
  let ι := Fin (Module.finrank k E)
  let M₀ := LinearMap.toMatrixAlgEquiv b (L₀.comp S)
  let M₁ := LinearMap.toMatrixAlgEquiv b (L₁.comp S)
  let M : Matrix ι ι (Polynomial k) := fun i j =>
    (1 - Polynomial.X) * Polynomial.C (M₀ i j) + Polynomial.X * Polynomial.C (M₁ i j)
  have e (t : k) : M.det.eval t =
      (LinearMap.toMatrixAlgEquiv b ((blend L₀ L₁ t).comp S)).det := by
    change (Polynomial.evalRingHom t) (M.det) = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    have he : (blend L₀ L₁ t).comp S = (1-t) • L₀.comp S + t • L₁.comp S := by
      apply LinearMap.ext
      intro x
      rfl
    rw [he, map_add, map_smul, map_smul]
    simp [M, M₀, M₁, smul_eq_mul, Polynomial.evalRingHom]
    exact mul_comm _ _
  refine ⟨M.det, ?_, ?_⟩
  · intro t h
    rw [e, h]
    change (LinearMap.toMatrixAlgEquiv b 1).det = 1
    rw [map_one, Matrix.det_one]
  · intro t h
    have hu : IsUnit (LinearMap.toMatrixAlgEquiv b ((blend L₀ L₁ t).comp S)) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fun h₀ => h ((e t).trans h₀)))
    obtain ⟨g, hg⟩ := (IsUnit.map (LinearMap.toMatrixAlgEquiv b).symm hu).exists_right_inv
    rw [AlgEquiv.symm_apply_apply] at hg
    intro x
    exact ⟨S (g x), DFunLike.congr_fun hg x⟩

/-- The chosen open need not be the maximal rank locus; it is enough
that it contains both endpoints and misses only finitely many points. -/
theorem principal_open {E : Submodule k V} [FiniteDimensional k E]
    {L₀ L₁ : D →ₗ[k] V} (h₀ : LinearMap.range L₀ = E) (h₁ : LinearMap.range L₁ = E) :
    ∃ p : Polynomial k, p.eval 0 = 1 ∧ p.eval 1 = 1 ∧
      {t : k | p.eval t = 0}.Finite ∧
      ∀ t, p.eval t ≠ 0 → LinearMap.range (blend L₀ L₁ t) = E := by
  let F₀ := L₀.codRestrict E (fun x => h₀ ▸ LinearMap.mem_range_self L₀ x)
  let F₁ := L₁.codRestrict E (fun x => h₁ ▸ LinearMap.mem_range_self L₁ x)
  have e₀ : LinearMap.range F₀ = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    have h : (x : V) ∈ LinearMap.range L₀ := h₀.symm ▸ x.property
    obtain ⟨d, e⟩ := h
    exact ⟨d, Subtype.ext e⟩
  have e₁ : LinearMap.range F₁ = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro x
    have h : (x : V) ∈ LinearMap.range L₁ := h₁.symm ▸ x.property
    obtain ⟨d, e⟩ := h
    exact ⟨d, Subtype.ext e⟩
  obtain ⟨S₀, hs₀⟩ := F₀.exists_rightInverse_of_surjective e₀
  obtain ⟨S₁, hs₁⟩ := F₁.exists_rightInverse_of_surjective e₁
  obtain ⟨p₀, hp₀, sur₀⟩ := determinant_certificate F₀ F₁ S₀
  obtain ⟨p₁, hp₁, sur₁⟩ := determinant_certificate F₀ F₁ S₁
  let p : Polynomial k := (1 - Polynomial.X) * p₀ + Polynomial.X * p₁
  have pe₀ : p.eval 0 = 1 := by simpa [p] using hp₀ 0 (by simpa using hs₀)
  have pe₁ : p.eval 1 = 1 := by simpa [p] using hp₁ 1 (by simpa using hs₁)
  refine ⟨p, pe₀, pe₁, Polynomial.finite_setOf_isRoot (fun h => by simp [h] at pe₀), ?_⟩
  intro t h
  have eo : Function.Surjective (blend F₀ F₁ t) := by
    by_cases e : p₀.eval t = 0
    · apply sur₁ t
      intro e'
      apply h
      simp [p, e, e']
    · exact sur₀ t e
  apply le_antisymm (blend_range_le h₀.le h₁.le t)
  intro x hx
  obtain ⟨a, ha⟩ := eo ⟨x,hx⟩
  exact ⟨a, congrArg Subtype.val ha⟩

#print axioms blend_range_le
#print axioms differential_image
#print axioms differential_rank
#print axioms diff_formula
#print axioms principal_open

end HigherReconstruction.Moser.Algebraic

