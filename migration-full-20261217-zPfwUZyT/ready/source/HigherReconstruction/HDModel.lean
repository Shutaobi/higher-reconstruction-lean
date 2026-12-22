import HigherReconstruction.HCEquiv
import HigherReconstruction.GUFamily
import HigherReconstruction.GVSurface

/-!
# Actual matrix factorization surface coordinates from the completed chart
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

set_option maxRecDepth 8000
set_option maxHeartbeats 5500000


open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars

def timeMap (c : K) : Time.FibreMap (Local.BaseRing c) (centralRing K) :=
  ⟨(overRing c).toRingHom,Local.time c,ring_onto c,fun x => ring_kernel x⟩

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    {Γ P : Type u} [Ring Γ] [Algebra (Local.BaseRing c) Γ]
    [Ring P] [Algebra (Local.BaseRing c) P]
    {N : ℕ → Type u} [∀ n, AddCommGroup (N n)] [∀ n, Module (Local.BaseRing c) (N n)]
    {i : Γ →ₐ[Local.BaseRing c] P} {d₀ : P →ₗ[Local.BaseRing c] N 0}
    {d : ∀ n, N n →ₗ[Local.BaseRing c] N (n+1)}
open Chart
namespace Model
variable (U : Model c M) (q : U.actualCut) (D : Time.Atlas (Local.BaseRing c) Γ M)
    (a : Time.Central (Local.time c) i.toLinearMap d₀ d)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

theorem sections_on_fibre :
    letI : ∀ j, Module (centralRing K) (D.Piece (Local.time c) i d₀ j) :=
      D.pieceScalars (timeMap c) i d₀
    ∃ e : U.surface.Coker ≃ₗ[centralRing K] D.Family (Local.time c) i d₀,
      (∀ x, e (U.over q x) = D.restrict (Local.time c) a.original.zero x) ∧
      ∀ x j k, e (U.over q (D.mark j x)) k =
        if k=j then e (U.over q x) k else 0 :=
  D.coordinates (timeMap c) a (U.over q) (U.over_onto q) (U.over_kernel q)

#print axioms sections_on_fibre
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

