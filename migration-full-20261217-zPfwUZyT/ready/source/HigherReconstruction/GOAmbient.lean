import HigherReconstruction.GNResult
import HigherReconstruction.FEResult

/-!
# The actual hypersurface matrix factorization and its reduced presentation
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



open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

local instance : IsDomain (S K) := NoZeroDivisors.to_isDomain _

def equation (c : K) : Hyp (S K) (Local.BaseRing c) where
  w := H_c c
  reg := fun _ _ h => mul_left_cancel₀ (Local.H_nonzero c) h
  onto := Ideal.Quotient.mk_surjective
  zero := fun x => by
    change Ideal.Quotient.mk (Local.equation c) x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem,Local.equation,Ideal.mem_span_singleton]
    exact ⟨fun ⟨y,h⟩ => ⟨y,h.symm⟩,fun ⟨y,h⟩ => ⟨y,h.symm⟩⟩

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]

/-- A literal pair whose two composites are multiplication by H_c.
The comparison after reducing modulo H_c is included. -/
structure Model (c : K) (M : Type u) [AddCommGroup M] [Module (Local.BaseRing c) M]
    [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M] where
  m : ℕ
  n : ℕ
  e : Slice (S K) (Fin m → S K) (Fin n → S K) M
  d : Pair (equation c) m n
  r : Reduced e d

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M] in
theorem factor (out : Result c M) : Nonempty (Model c M) := by
  letI := Height.ambient_noetherian K
  letI := out.1
  obtain ⟨m,n,⟨e⟩⟩ := mcm_presentation (equation c) (Height.disk_system K) out.2.2.1.2
  obtain ⟨d,first⟩ := (equation c).pair e
  obtain ⟨r⟩ := reduced_of first
  exact ⟨⟨m,n,e,d,r⟩⟩

#print axioms equation
#print axioms factor

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

