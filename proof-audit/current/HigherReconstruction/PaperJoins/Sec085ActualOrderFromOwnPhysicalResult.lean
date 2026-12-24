import HigherReconstruction.PaperJoins.Sec081MarkedComparisonAndPinnedExhibitsFromActualClosure
import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData
import HigherReconstruction.PaperJoins.Sec085OrderFromSameActualLocusAndThird
import HigherReconstruction.IJOrder
import HigherReconstruction.HVLocus
import HigherReconstruction.HUBase
import HigherReconstruction.PeifferGenerator
import HigherReconstruction.PeifferNoSummand
import HigherReconstruction.D5GeoKernelFull

/-! The ordinary §5.3 order on the SAME physical H_c module.
Its depth and third projectives come from the genuine marked
comparison. The dimension of its singular-prime set does not require
assuming a Jacobian criterion equality with a chosen ideal: the
verified support_system criterion and own free-off locus give the
needed inclusion. The closed prime is singular by the actual nonzero
stable quotient. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard FiniteQuotient.Recognition.Periodic
open Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.Modifying
open Fibre.McKay IsLocalRing
attribute [local instance] Ordered.scalars
attribute [local instance] Fibre.MF.scalars local_ring
attribute [local instance] HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.noeth
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ j,AddCommGroup (A j)] [∀ j,Module (centralRing K) (A j)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable (b : MarkedComparison s A D) (p : Presented D)

def originalActualOrderFromOwnPhysicalResult85
    (result : Result c M) (mck : McKayClass K A)
    (noFree : IsEmpty (Corner (Local.BaseRing c) M))
    (serre : Height.Serre (S K)) :
    letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
    PeifferBar.Adjoined.Modifying.Order K (Local.BaseRing c) M := by
  letI : IsDomain (Local.BaseRing c) := (Local.normal_of_serre c serre).1
  letI : IsDomain (S K) := NoZeroDivisors.to_isDomain _
  letI : IsNoetherianRing (S K) := Height.ambient_noetherian K
  letI : Module.Finite (Local.BaseRing c) M := result.1
  letI : Nontrivial M := by
    rcases subsingleton_or_nontrivial M with h|h
    · exact False.elim (result.2.1 (Module.Free.of_subsingleton _ _))
    · exact h
  letI : Nontrivial ((Standard.C (Local.BaseRing c) M).A K) := Standard.nonzero K noFree
  have third := HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer.GeometryMap.Reduction.Model.end_dimension
    b.U b.q result b.match_disk p mck b.e
  exact orderFromSameActualLocusAndThird85 (k:=K) (R:=Local.BaseRing c) (M:=M) (S:=S K)
    (Reduction.equation c) (Height.disk_system K) (Local.normal_of_serre c serre)
    (Local.dimension c) (MarkedData.actual_residue c)
    result.2.2.2.2.1.2 third b.U.locus

#print axioms originalActualOrderFromOwnPhysicalResult85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
