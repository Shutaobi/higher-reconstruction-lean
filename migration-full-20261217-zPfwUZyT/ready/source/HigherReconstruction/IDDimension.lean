import HigherReconstruction.ICMcKay
import HigherReconstruction.HKOrbit
import HigherReconstruction.HIEndpoint

/-!
# The actual D₅ endomorphism algebra has projective third syzygies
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


namespace Model
variable (U : Model c M)

theorem end_dimension (q : U.actualCut) (out : Result c M) (h : Matches s φ)
    (p : Presented D) (a : McKayClass K A)
    (e : U.surface.Coker ≃ₗ[centralRing K] (∀ i, A i)) :
    ThirdProjective (Module.End (Local.BaseRing c) (Local.BaseRing c × M))ᵐᵒᵖ := by
  letI : Module.Finite (Local.BaseRing c) M := out.1
  letI := isNoetherianRing_of_surjective _ _ (overRing c).toRingHom (ring_onto c)
  have hx := Local.in_maximal c (Local.dy c) (by simp)
  have hy := Local.in_maximal c (Local.dz c) (by simp)
  have ht := Local.in_maximal c (Local.time c) (by simp)
  have d : QuotMap (Local.time c) (U.over q) :=
    ⟨ring_onto c,U.over_onto q,U.over_kernel q⟩
  exact d.third K (fun z => ring_kernel z) hx hy ht (central_max hx) (central_max hy)
    out.2.2.2.1.1.1 out.2.2.2.2.1.1.1 (null_power h p hx) (null_power h p hy) a e

end Model

theorem SurfaceData.third (h : SurfaceData s A) (a : McKayClass K A) (p : Presented D) :
    ThirdProjective (Module.End (Local.BaseRing c) (Local.BaseRing c × M))ᵐᵒᵖ := by
  obtain ⟨U,_,q,_,e,_,match_disk,_⟩ := h.both_fibres a.orbit p
  exact U.end_dimension q (after_deletion h.forget).1 match_disk p a e

#print axioms Model.end_dimension
#print axioms SurfaceData.third

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

