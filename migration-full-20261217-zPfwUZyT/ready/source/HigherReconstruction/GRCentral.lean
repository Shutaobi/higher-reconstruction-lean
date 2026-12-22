import HigherReconstruction.GQModel
import HigherReconstruction.GRQuot

/-!
# The nonfree generator cuts out the reduced cokernel, not an abstract replacement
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

variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

omit [Module K M] [IsScalarTower K (Local.BaseRing c) M]

abbrev actualCut := Fibre.Disk.Cut (Fibre.actual K) U.mf U.e

theorem exists_cut : Nonempty U.actualCut :=
  (Fibre.actual K).cut U.mf U.e U.first

include U in
theorem regular_time : Function.Injective (fun x : M => (Fibre.actual K).t • x) :=
  (Fibre.actual K).onModule_inj U.mf U.e U.first (Fibre.regular c)

theorem regular_reduced : Function.Injective U.surface.d₁ :=
  U.reduced.d₁_inj (Fibre.regular c)

def byTime (q : U.actualCut) :
    letI := Module.compHom U.surface.Coker (Fibre.actual K).φ.toRingHom
    (M ⧸ (Fibre.actual K).time M) ≃ₗ[S K] U.surface.Coker :=
  q.quotient

theorem byTime_lift (q : U.actualCut) (v : Fin U.n → S K) :
    U.byTime q (Submodule.Quotient.mk (U.e.p v)) =
      U.surface.proj ((Fibre.actual K).onFree U.n v) :=
  q.quotient_lift v

#print axioms exists_cut
#print axioms regular_time
#print axioms byTime_lift

end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

