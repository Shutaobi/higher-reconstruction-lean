import HigherReconstruction.IEDual
import HigherReconstruction.IEFamily
import HigherReconstruction.HJFinite

/-!
# Right-module variance for the actual geometric generator, before any CY citation
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 180000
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

/-- No proposed α or independently chosen generator is an argument. -/
theorem DataOn.variance (h : DataOn s) :
    Module.IsReflexive R₀ P₀ ∧ Module.IsReflexive R₀ D₀ ∧
    Module.Finite R₀ D₀ ∧ MCM c D₀ ∧ MCM c (Γ₀)ᵐᵒᵖ ∧
    MCM c (Module.End R₀ D₀) ∧
    ∃ θ : (Γ₀)ᵐᵒᵖ ≃ₐ[R₀] Module.End R₀ D₀,
      ∀ a f x, θ (MulOpposite.op a) f x = f (a x) := by
  haveI := h.generator_reflexive
  have out := (before_deletion h).1
  haveI : Module.Finite R₀ M := out.1
  haveI : Module.Finite R₀ P₀ := Fibre.McKay.finite_pair
  let θ := DualEnd.opposite R₀ P₀
  exact ⟨inferInstance,inferInstance,inferInstance,out.dual,out.opposite,
    out.transposed θ,θ,DualEnd.opposite_apply R₀ P₀⟩

#print axioms DataOn.variance

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

