import HigherReconstruction.GNComplete
import HigherReconstruction.PeifferTranspose
import Mathlib.Algebra.Module.Equiv.Opposite

/-!
# Pulling maximal depth through the opposite algebra and every transpose
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 48000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]

set_option maxRecDepth 8000
set_option maxHeartbeats 3600000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

open Module
variable {s : Symbols (Stable (Local.BaseRing c) M)}
local notation "R₀" => Local.BaseRing c
local notation "P₀" => Local.BaseRing c × M
local notation "Γ₀" => Module.End (Local.BaseRing c) (Local.BaseRing c × M)
local notation "D₀" => Module.Dual (Local.BaseRing c) (Local.BaseRing c × M)


omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

theorem Result.along {T : Type u} [AddCommGroup T] [Module R₀ T]
    (r : Result c M) (e : Γ₀ ≃ₗ[R₀] T) : MCM c T := by
  haveI : Nontrivial T := e.symm.surjective.nontrivial
  exact r.2.2.2.2.2 _ e.symm.toLinearMap e.toLinearMap
    (LinearMap.ext e.apply_symm_apply)

theorem Result.opposite (r : Result c M) : MCM c (Γ₀)ᵐᵒᵖ :=
  r.along (MulOpposite.opLinearEquiv R₀)

theorem Result.transposed (r : Result c M) (e : (Γ₀)ᵐᵒᵖ ≃ₐ[R₀] Module.End R₀ D₀) :
    MCM c (Module.End R₀ D₀) :=
  r.along ((MulOpposite.opLinearEquiv R₀).trans e.toLinearEquiv)

theorem Result.dual (r : Result c M) : MCM c D₀ := by
  let j := LinearMap.inl R₀ R₀ M
  let q := LinearMap.fst R₀ R₀ M
  let i : D₀ →ₗ[R₀] Γ₀ := LinearMap.llcomp R₀ P₀ R₀ P₀ j
  let p : Γ₀ →ₗ[R₀] D₀ := LinearMap.llcomp R₀ P₀ P₀ R₀ q
  haveI : Nontrivial D₀ := ⟨q,0,fun h => one_ne_zero (LinearMap.congr_fun h (1,0))⟩
  exact r.2.2.2.2.2 _ i p rfl

#print axioms Result.opposite
#print axioms Result.transposed
#print axioms Result.dual

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

