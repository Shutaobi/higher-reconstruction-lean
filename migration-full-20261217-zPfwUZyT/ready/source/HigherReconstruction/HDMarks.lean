import HigherReconstruction.HDModel

/-!
# Pointwise McKay comparison and the required projection identities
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
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]


section
variable {P Q : Type u} [Ring P] [Algebra (Local.BaseRing c) P]
    [AddCommGroup Q] [Module (Local.BaseRing c) Q]

/-- The only McKay comparison requested on sections: for each vertex
separately the column of the reduced Čech kernel is the corresponding
surface module. The family endomorphism algebra, M and its factorization
do not appear. -/
def OnColumns (d₀ : P →ₗ[Local.BaseRing c] Q)
    (v : Option V → P) (A : V → Type u)
    [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)] : Prop :=
  ∀ i : V,
    let L : Type u := Time.column (Local.time c) d₀ (v (some i)) (v none)
    letI : Module (centralRing K) L := (timeMap c).scalars (X:=L) (fun x => Time.column_time x)
    Nonempty (L ≃ₗ[centralRing K] A i)
end

/-- M/tM identified via the actual MF cokernel, with all idempotents. -/
def Wired (s : Symbols (Stable (Local.BaseRing c) M))
    [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
    (U : Model c M) (q : U.actualCut)
    (A : V → Type u) [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)] : Prop :=
  ∃ (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i))
    (m : V → Module.End (Local.BaseRing c) M),
    (∀ j, s.vertex j = Ideal.Quotient.mk (freeIdeal (Local.BaseRing c) M) (m j)) ∧
    ∀ x j k, e (U.over q (m j x)) k = if k=j then e (U.over q x) k else 0

#print axioms OnColumns
#print axioms Wired

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

