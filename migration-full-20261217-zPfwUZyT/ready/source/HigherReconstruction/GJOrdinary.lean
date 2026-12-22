import HigherReconstruction.GJRealize
import HigherReconstruction.GJPair

/-!
# Constancy of the marked ordinary algebra of the geometric family
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Disk GenericDoubleRoot Singular Affine
open scoped TensorProduct
attribute [local instance] Disk.Ordered.scalars
universe u
variable {K : Type u} [Field K] {c : K}
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3000000
open FiniteQuotient FiniteQuotient.Standard Cech BalancedModel

namespace GeometryMap
variable [CharZero K] {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module K M] [IsScalarTower K (Local.BaseRing c) M]



/-- The marked stable algebra is constant as a K-algebra, with explicit
charts identifying each disk action, and an explicit transition compatible
with all completed path jets. No claim of K[[t]]-linear constancy. -/
theorem ordinary_family {d : K} {N : Type u} [AddCommGroup N] [Module (Local.BaseRing d) N]
    [Module K N] [IsScalarTower K (Local.BaseRing d) N]
    {s : Symbols (Stable (Local.BaseRing c) M)} {t : Symbols (Stable (Local.BaseRing d) N)}
    (h : Realized s) (k : Realized t) : Compared s t :=
  compare_models (identify h) (identify k)

#print axioms ordinary_family

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

