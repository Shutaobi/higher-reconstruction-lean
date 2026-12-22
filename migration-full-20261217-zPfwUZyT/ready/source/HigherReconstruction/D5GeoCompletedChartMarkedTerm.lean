import HigherReconstruction.D5GeoCompletedChartProduct
import HigherReconstruction.D5GeoCompletedChartTerm

/-! Algebra form of the same original-section comparison on a square.
The marking includes the literal map applied to one chart section. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open scoped TensorProduct
universe u
set_option maxHeartbeats 1200000
attribute [local instance high] Algebra.toModule
variable {B O U D Z : Type u} [CommRing B] [CommRing O] [CommRing U] [CommRing D]
  [CommRing Z] [Algebra B O] [Algebra B U] [Algebra O D] [Algebra D Z] [Algebra U Z]
  {Γ : Type u} [Ring Γ] [Algebra B Γ] [Algebra U Γ] [IsScalarTower B U Γ]
  [Algebra D (O ⊗[B] Γ)] [IsScalarTower O D (O ⊗[B] Γ)]
  (L : Square B O U D Z) (h : Original L Γ)

def chartIns : Γ →+* Z ⊗[D] (O ⊗[B] Γ) :=
  (Algebra.TensorProduct.includeRight.toRingHom).comp
    Algebra.TensorProduct.includeRight.toRingHom

def markedTerm (h : Original L Γ) : Z ⊗[D] (O ⊗[B] Γ) ≃ₐ[Z] Z ⊗[U] Γ :=
  originalAlgebra (U:=U) (Z:=Z) (Γ:=Γ) (A:=Z ⊗[D] (O ⊗[B] Γ))
    (term L h) (chartIns (B:=B) (O:=O) (D:=D) (Z:=Z) (Γ:=Γ)) (term_original L h)

theorem markedTerm_original (x : Γ) :
    markedTerm L h ((1:Z) ⊗ₜ[D] ((1:O) ⊗ₜ[B] x)) = (1:Z) ⊗ₜ[U] x :=
  term_original L h x

theorem markedTerm_scalar (r : Z) (x : Γ) :
    markedTerm L h (r ⊗ₜ[D] ((1:O) ⊗ₜ[B] x)) = r ⊗ₜ[U] x := by
  have h1 := congrArg (fun y : Z ⊗[U] Γ => r • y) (markedTerm_original L h x)
  change r • markedTerm L h ((1:Z) ⊗ₜ[D] ((1:O) ⊗ₜ[B] x)) = r • ((1:Z) ⊗ₜ[U] x) at h1
  rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one] at h1
  exact h1

variable {Δ : Type u} [Ring Δ] [Algebra B Δ] [Algebra U Δ] [IsScalarTower B U Δ]
  [Algebra D (O ⊗[B] Δ)] [IsScalarTower O D (O ⊗[B] Δ)]

theorem markedTerm_natural (h' : Original L Δ)
    (f : Γ →ₗ[U] Δ) (g : O ⊗[B] Γ →ₗ[D] O ⊗[B] Δ)
    (hg : ∀ n : Γ, g ((1 : O) ⊗ₜ[B] n) = (1 : O) ⊗ₜ[B] (f n))
    (x : Z ⊗[D] (O ⊗[B] Γ)) :
    markedTerm L h' (g.baseChange Z x) = f.baseChange Z (markedTerm L h x) :=
  term_natural L h h' f g hg x

#print axioms markedTerm_original
#print axioms markedTerm_scalar
#print axioms markedTerm_natural
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
