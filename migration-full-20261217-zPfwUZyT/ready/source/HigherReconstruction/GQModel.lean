import HigherReconstruction.GOAmbient
import HigherReconstruction.GQCentral
import HigherReconstruction.GPReduce

/-!
# The actual matrix factorization of M before and after reduction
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

def mf : Fibre.MF (S K) (H_c c) U.m U.n :=
  ⟨U.d.B,U.d.A,U.d.BA,U.d.AB⟩

theorem first : U.mf.d₁ = U.e.i := U.r.first

abbrev reduced := (Fibre.actual K).reduce U.mf

theorem central₀₁ (v : Fin U.m → Ring3 K) :
    U.reduced.d₀ (U.reduced.d₁ v) = (Surface.surf : Ring3 K) • v := by
  rw [Fibre.MF.d₀₁,Fibre.specialise]

theorem central₁₀ (v : Fin U.n → Ring3 K) :
    U.reduced.d₁ (U.reduced.d₀ v) = (Surface.surf : Ring3 K) • v := by
  rw [Fibre.MF.d₁₀,Fibre.specialise]

def surface : Fibre.MF (Ring3 K) Surface.surf U.m U.n :=
  ⟨U.reduced.d₀,U.reduced.d₁,U.central₀₁,U.central₁₀⟩

theorem reduce₀ (v : Fin U.n → S K) :
    U.surface.d₀ ((Fibre.actual K).onFree U.n v) =
      (Fibre.actual K).onFree U.m (U.mf.d₀ v) :=
  (Fibre.actual K).reduce_d₀_apply U.mf v

theorem reduce₁ (v : Fin U.m → S K) :
    U.surface.d₁ ((Fibre.actual K).onFree U.m v) =
      (Fibre.actual K).onFree U.n (U.mf.d₁ v) :=
  (Fibre.actual K).reduce_d₁_apply U.mf v

#print axioms mf
#print axioms surface
#print axioms reduce₁

end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

