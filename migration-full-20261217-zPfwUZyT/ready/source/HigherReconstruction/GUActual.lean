import HigherReconstruction.GTModel
import HigherReconstruction.GUEven
import HigherReconstruction.GISymbols

/-!
# The marked and central even algebras of the two actual factorizations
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
set_option maxHeartbeats 4500000

open FiniteQuotient.Recognition.Periodic
attribute [local instance] local_ring noeth

namespace Reduction

attribute [local instance] Fibre.MF.scalars
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
open Chart
namespace Model
variable (U : Model c M)

abbrev centralEven : U.surface.Even K (Stable (centralRing K) U.surface.Coker) :=
  U.surface.cokerEven K (surf_regular K)

omit [CharZero K] in
theorem compatibleScalars (R : Type u) [CommRing R] [Algebra K R] [Algebra (S K) R]
    [IsScalarTower K (S K) R] [Module R M] [IsScalarTower K R M] [IsScalarTower (S K) R M] : IsScalarTower K (S K) M := by
  apply IsScalarTower.of_algebraMap_smul (R:=K) (A:=S K) (M:=M)
  intro a x
  rw [←IsScalarTower.algebraMap_smul R (algebraMap K (S K) a) x,
      ←IsScalarTower.algebraMap_apply K (S K) R,
      IsScalarTower.algebraMap_smul]


abbrev even : U.mf.Even K (Stable (Local.BaseRing c) M) := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  exact U.frame.even K

theorem even_time :
    U.even.classes.q ((U.mf.times (Fibre.actual K)).flip.cycles (U.mf.unity K)) =
      scalarAt c M PowerSeries.X := by
  letI := compatibleScalars (K:=K) (M:=M) (Local.BaseRing c)
  rw [scalarAt,Section.axis_X]
  exact U.frame.even_time (Fibre.actual K)

variable {s : Symbols (Stable (Local.BaseRing c) M)}
    (φ : Stable (Local.BaseRing c) M ≃ₐ[K] Disk.Quot c)

abbrev markedEven := U.even.transport φ

theorem marked_time (matchφ : Matches s φ) :
    (U.markedEven φ).classes.q ((U.mf.times (Fibre.actual K)).flip.cycles (U.mf.unity K)) =
      algebraMap (Base K) (Disk.Quot c) Disk.t := by
  rw [markedEven,Fibre.MF.Even.transport_apply,U.even_time]
  exact matchφ.2.2 _

theorem marked_times (matchφ : Matches s φ) (z : U.mf.ZE K) :
    (U.markedEven φ).classes.q ((U.mf.times (Fibre.actual K)).flip.cycles z) =
    algebraMap (Base K) (Disk.Quot c) Disk.t * (U.markedEven φ).classes.q z := by
  rw [← U.marked_time φ matchφ,←(U.markedEven φ).mul]
  rfl

#print axioms even
#print axioms centralEven
#print axioms marked_times
end Model

end Reduction

end GeometryMap
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

