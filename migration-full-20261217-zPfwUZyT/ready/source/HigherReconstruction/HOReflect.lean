import HigherReconstruction.HOTest
import HigherReconstruction.HONoShift
import HigherReconstruction.HKAction
import HigherReconstruction.HMRows

/-!
# The intrinsic syzygy action on the named D₅ list exchanges the two short leaves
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

open Chart IsLocalRing
open Fibre.McKay
attribute [local instance] central_local
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]

theorem not_identity (a : McKayClass K A) (r : K) (hr : r*r = -1) :
    ¬ Action (centralRing K) A 1 := by
  intro act
  let c : K := 0
  exact Fibre.Spin.no_shift r hr ((Fibre.Spin.test r hr).test_identity (surf_regular K) a
    act (central_pair c) (central_max (Local.in_maximal c (Local.dy c) (by simp)))
    (central_max (Local.in_maximal c (Local.dz c) (by simp))))

theorem spin_exchange (a : McKayClass K A) (r : K) (hr : r*r = -1)
    {σ : Equiv.Perm V} (act : Action (centralRing K) A σ) (arm : MOV.Arm σ) :
    ∀ i, σ i = MOV.reflect i := by
  rcases arm with ⟨h₀,h₁,h₂,⟨h₃,h₄⟩|⟨h₃,h₄⟩⟩
  · have hid : σ = 1 := by
      apply Equiv.ext
      intro i
      fin_cases i
      · exact h₀
      · exact h₁
      · exact h₂
      · exact h₃
      · exact h₄
    exact (not_identity a r hr (hid ▸ act)).elim
  · intro i
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

#print axioms not_identity
#print axioms spin_exchange

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

