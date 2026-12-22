import HigherReconstruction.IDDimension
import HigherReconstruction.HNData

/-!
# The chosen cycles act on the five distinguished surface columns after reduction of the whole order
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

open HigherReconstruction.D5Contact.Formal.Geometry.Fibre
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.FibreLift
attribute [local instance] MF.scalars
variable {s : Symbols (Stable (Local.BaseRing c) M)}
    {φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c}
    {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
open FiniteQuotient.Central
attribute [local instance] central_local
variable {A : V → Type u} [∀ i, AddCommGroup (A i)] [∀ i, Module (centralRing K) (A i)]


namespace MarkedComparison
variable (b : MarkedComparison s A D)

abbrev End₃ (c : K) (M : Type u) [AddCommGroup M] [Module (Local.BaseRing c) M] :=
  Module.End (Local.BaseRing c) (Local.BaseRing c × M)

abbrev End₂ := Module.End (centralRing K) (centralRing K × b.U.surface.Coker)

def column (i : V) : (End₃ c M)ᵐᵒᵖ :=
  MulOpposite.op ((0 : Module.End (Local.BaseRing c) (Local.BaseRing c)).prodMap
    (b.U.frame.act (b.z i)))

theorem marked_cut (out : Result c M) (p : Presented D) :
    ∃ ρ : (End₃ c M)ᵐᵒᵖ →+* b.End₂ᵐᵒᵖ,
      Central.Cut (Local.time c) ρ ∧
      (∀ a z, (ρ a).unop (augmented (b.U.over b.q) z) =
        augmented (b.U.over b.q) (a.unop z)) ∧
      (∀ (i : V) (v : centralRing K × b.U.surface.Coker),
        ((ρ (b.column i)).unop v).1 = 0 ∧
        ∀ j, b.e ((ρ (b.column i)).unop v).2 j = if j=i then b.e v.2 j else 0) := by
  letI : Module.Finite (Local.BaseRing c) M := out.1
  letI : Module.Finite (Local.BaseRing c) (Local.BaseRing c × M) := McKay.finite_pair
  have hx := Local.in_maximal c (Local.dy c) (by simp)
  have hy := Local.in_maximal c (Local.dz c) (by simp)
  have d : QuotMap (Local.time c) (b.U.over b.q) :=
    ⟨ring_onto c,b.U.over_onto b.q,b.U.over_kernel b.q⟩
  have v := d.augment (fun z => ring_kernel z)
  obtain ⟨ρ,cut,action⟩ := v.regular_cut hx hy out.2.2.2.1.1.1 out.2.2.2.2.1.1.1
    (add_free (null_power b.match_disk p hx)) (add_free (null_power b.match_disk p hy))
  refine ⟨ρ,cut,action,fun i z => ?_⟩
  obtain ⟨x,rfl⟩ := v.onto z
  rw [action]
  constructor
  · exact map_zero (overRing c)
  · intro j
    change b.e (b.U.over b.q (b.U.frame.act (b.z i) x.2)) j =
      if j=i then b.e (b.U.over b.q x.2) j else 0
    rw [b.U.over_action,b.projects]

#print axioms marked_cut
end MarkedComparison

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

