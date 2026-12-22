import HigherReconstruction.FixedPhi

/-!
# Normalized versus unrestricted ordinary algebraic cochains in degree 3

For normalized 3-cocycles, equality modulo unrestricted bilinear
coboundaries is equivalent to equality modulo normalized ones.
This is the exact comparison required for the arity-three argument.
No global comparison theorem for all degrees is invoked.
-/

namespace HigherReconstruction.FixedPhi.Actions

variable {k C A M : Type*} [Field k] [CommRing C] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module C M] (a : Actions k C A M)

/-- If δf is normalized in its first and last variables, replace
f(x,y) by f(x,y) − x·f(1,1)·y. Its coboundary is unchanged. -/
theorem normalized_boundary (f : A →ₗ[k] A →ₗ[k] M)
    (hfirst : ∀ x y, d2 a.left a.right (fun i j ↦ f i j) 1 x y = 0)
    (hlast : ∀ x y, d2 a.left a.right (fun i j ↦ f i j) x y 1 = 0) :
    ∃ g : A → A → M, Normal2 k g ∧
      d2 a.left a.right g = d2 a.left a.right (fun i j ↦ f i j) := by
  have h₁ (y : A) : f 1 y = a.R (f 1 1) y := by
    simpa only [d2, left, right, a.L_one, one_mul, sub_self, zero_add, sub_eq_zero]
      using hfirst 1 y
  have h₂ (x : A) : a.L x (f 1 1) = f x 1 := by
    simpa only [d2, left, right, a.R_one, mul_one, sub_add_cancel, sub_eq_zero]
      using hlast x 1
  refine ⟨fun x y ↦ f x y - a.L x (a.R (f 1 1) y), ?_, ?_⟩
  · constructor
    · intro x y z
      simp only [map_add, LinearMap.add_apply]
      abel
    · intro x y z
      simp only [map_add]
      abel
    · intro r x y
      simp only [map_smul, LinearMap.smul_apply, smul_sub]
    · intro r x y
      simp only [map_smul, smul_sub]
    · intro y
      rw [a.L_one, h₁, sub_self]
    · intro x
      rw [a.R_one, h₂, sub_self]
  · funext x y z
    simp only [d2, left, right, map_sub, LinearMap.sub_apply, a.L_mul, a.R_mul, a.LR]
    abel

variable [SMulCommClass C k M]

theorem kappa_eq_of_boundary (x y : a.cycles) (f : A →ₗ[k] A →ₗ[k] M)
    (he : d2 a.left a.right (fun i j ↦ f i j) = x.val - y.val) :
    a.kappa x = a.kappa y := by
  have hx : a.Cycle x.val := x.property
  have hy : a.Cycle y.val := y.property
  obtain ⟨g, hg, hδ⟩ := a.normalized_boundary f
    (fun i j ↦ by rw [he]; simp only [Pi.sub_apply, hx.one1, hy.one1, sub_self])
    (fun i j ↦ by rw [he]; simp only [Pi.sub_apply, hx.one3, hy.one3, sub_self])
  rw [kappa, kappa, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  exact ⟨g, hg, hδ.trans he⟩

/-- No invocation of the normalization theorem is hidden in this equivalence. -/
theorem kappa_eq_iff_boundary (x y : a.cycles) :
    a.kappa x = a.kappa y ↔ ∃ f : A →ₗ[k] A →ₗ[k] M,
      d2 a.left a.right (fun i j ↦ f i j) = x.val - y.val := by
  constructor
  · intro h
    rw [kappa, kappa, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h
    obtain ⟨f, hf, he⟩ := h
    exact ⟨LinearMap.mk₂ k f hf.add1 hf.smul1 hf.add2 hf.smul2, he⟩
  · rintro ⟨f, he⟩
    exact a.kappa_eq_of_boundary x y f he

#print axioms normalized_boundary
#print axioms kappa_eq_iff_boundary

end HigherReconstruction.FixedPhi.Actions
