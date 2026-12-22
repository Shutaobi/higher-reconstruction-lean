import HigherReconstruction.DiagonalBRTVSYStalkOmegaMu

/-!
# The normalized inverse to the first syzygy projection

Keep the curried map, its vanishing on scalar-unit representatives,
the quotient lift and the tensor lift as separately typed definitions.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel

open scoped TensorProduct
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]
variable (W : Type u) [AddCommGroup W] [Module k W] [Module R W] [IsScalarTower k R W]

private def curried : R →ₗ[k] (W →ₗ[k] Ambient k R W) :=
  TensorProduct.curry (R:=k) (M:=R) (N:=W) (P:=Ambient k R W) (corrected k R W)

private def curriedKernel : Submodule k R :=
  LinearMap.ker (R:=k) (R₂:=k) (M:=R) (M₂:=W →ₗ[k] Ambient k R W)
    (τ₁₂:=RingHom.id k) (F:=R →ₗ[k] W →ₗ[k] Ambient k R W) (curried k R W)

private theorem scalar_unit_killed (c : k) : curried k R W (algebraMap k R c) = 0 := by
  apply LinearMap.ext
  intro x
  change corrected k R W (algebraMap k R c ⊗ₜ[k] x) = 0
  exact scalar_reduction_zero k R W c x

private theorem curried_kills :
    LinearMap.range (Algebra.linearMap k R) ≤ curriedKernel k R W := by
  intro r hr
  obtain ⟨c, rfl⟩ := LinearMap.mem_range.mp hr
  exact (LinearMap.mem_ker (f:=curried k R W)).mpr (scalar_unit_killed k R W c)

private def reducedCurried : Reduced k R →ₗ[k] W →ₗ[k] Ambient k R W :=
  (LinearMap.range (Algebra.linearMap k R)).liftQ
    (R₂:=k) (M₂:=W →ₗ[k] Ambient k R W) (τ₁₂:=RingHom.id k)
    (curried k R W) (curried_kills k R W)

/-- The inverse formula, descending through the scalar-unit subspace
rather than choosing representatives. -/
def back : ReducedTensor k R W →ₗ[k] Ambient k R W :=
  TensorProduct.lift (R:=k) (R₂:=k) (M:=Reduced k R) (N:=W) (P₂:=Ambient k R W)
    (σ₁₂:=RingHom.id k) (reducedCurried k R W)

theorem back_tmul (r : R) (x : W) :
    back k R W (letter k r ⊗ₜ[k] x) = r ⊗ₜ[k] x - 1 ⊗ₜ[k] (r • x) := by
  change corrected k R W (r ⊗ₜ[k] x) = _
  exact corrected_tmul k R W r x

theorem back_reduction : (back k R W).comp (reduction k R W) = corrected k R W := by
  refine TensorProduct.ext' (M:=R) (N:=W) ?_
  intro r x
  rw [LinearMap.comp_apply, reduction_tmul, back_tmul, corrected_tmul]

#print axioms back_tmul
#print axioms back_reduction

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaKernel
end
