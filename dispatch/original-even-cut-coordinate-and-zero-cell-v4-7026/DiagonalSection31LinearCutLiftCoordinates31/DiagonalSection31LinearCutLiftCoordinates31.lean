import HigherReconstruction.DiagonalTowerComplex

/-! A single cochain-cycle lift expressed through three linear
coordinates in an ambient coefficient space. This does not change the
quasi-isomorphism or enlarge either of its actual slices. -/
noncomputable section
namespace HigherReconstruction.DiagonalTower
universe u v w
variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ} {f : Chain D E}
variable {A₀ A₁ A₂ V : Type w} [AddCommGroup A₀] [Module Λ A₀]
  [AddCommGroup A₁] [Module Λ A₁] [AddCommGroup A₂] [Module Λ A₂]
  [AddCommGroup V] [Module Λ V]

theorem liftInLinearCoordinates31 (h : Quasi f) (d : ℤ)
    (i₀ : E.X d ≃ₗ[Λ] A₀) (i₁ : E.X (d+1) ≃ₗ[Λ] A₁)
    (i₂ : E.X (d+1+1) ≃ₗ[Λ] A₂) (q₀ : A₀ →ₗ[Λ] V) (q₁ : A₁ →ₗ[Λ] V)
    (q₂ : A₂ →ₗ[Λ] V) (L₀ L₁ : V →ₗ[Λ] V) (hq₂ : Function.Injective q₂)
    (s₀ : ∀ b, q₁ (i₁ (E.d d b)) = L₀ (q₀ (i₀ b)))
    (s₁ : ∀ b, q₂ (i₂ (E.d (d+1) b)) = L₁ (q₁ (i₁ b)))
    (y : A₁) (cyc : L₁ (q₁ y) = 0) :
    ∃ x : D.X (d+1), ∃ b : A₀, q₁ (i₁ (f.app (d+1) x)) + L₀ (q₀ b) = q₁ y := by
  let y₀ := i₁.symm y
  have hy : i₁ y₀ = y := i₁.apply_symm_apply y
  have hcyc : E.d (d+1) y₀ = 0 := by
    apply i₂.injective
    apply hq₂
    rw [s₁ y₀,hy,cyc,map_zero,map_zero]
  obtain ⟨x,_,b,hb⟩ := h.lift d y₀ hcyc
  refine ⟨x,i₀ b,?_⟩
  have eq : q₁ (i₁ (f.app (d+1) x + E.d d b)) = q₁ (i₁ y₀) :=
    congrArg (fun z : E.X (d+1) => q₁ (i₁ z)) hb
  rwa [i₁.map_add,q₁.map_add,s₀ b,hy] at eq

#print axioms liftInLinearCoordinates31
end HigherReconstruction.DiagonalTower
