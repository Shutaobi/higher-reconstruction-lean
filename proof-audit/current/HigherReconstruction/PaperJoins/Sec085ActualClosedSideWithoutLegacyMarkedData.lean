import HigherReconstruction.D5GeoKernelDuality
import HigherReconstruction.D5GeoKernelChart
import HigherReconstruction.HQSpecified
import HigherReconstruction.D5GeoPointCited
import HigherReconstruction.IDDimension

/-! The direct one-side consumer of the actual chosen marked comparison.
The geometric result and the marked comparison come from literal
physical Γ(T), q_R, old Cartan vertices, and true central columns.
The AR/LD/Booth inputs are the same named literature interfaces as in
the original proof.  No legacy SurfaceData/Trace.Frame premise remains. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferLinear PeifferBridge TwoTerm
open Fibre.McKay
attribute [local instance] Ordered.scalars tower
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
attribute [local instance] Transfer.disk_finite fibre Surface.ring Surface.alg Surface.uring Surface.ualg
attribute [local instance] Fibre.MF.scalars local_ring noeth
attribute [local instance] Exhibit.sring Exhibit.tring Exhibit.salg Exhibit.talg Exhibit.ring Exhibit.alg
attribute [local instance] Series.isLocal Series.isNoetherian
open scoped TensorProduct
universe u
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
variable {K : Type u} [Field K] [CharZero K] {c : K}
variable {M : Type u} [AddCommGroup M] [Module (Local.BaseRing c) M] [Module K M]
  [IsScalarTower K (Local.BaseRing c) M]
variable [Module (S K) M] [IsScalarTower (S K) (Local.BaseRing c) M]
variable {s : Symbols (Stable (Local.BaseRing c) M)}
variable {A : V→Type u} [∀ i,AddCommGroup (A i)] [∀ i,Module (centralRing K) (A i)]
variable {P : Type u} [Ring P] [Algebra K P] {D : Diagram (0 : Weyl.Vec K) P}
variable (b : MarkedComparison s A D) (p : Presented D) (hilb : MOV.Hilbert D)
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]

abbrev closedActualW85 := (Standard.C (Local.BaseRing c) M).data K
local notation "W₀" => closedActualW85 (K:=K) (c:=c) (M:=M)

abbrev actualClosedDiskLabel85 :
    ((Standard.C (Local.BaseRing c) M).A K)≃ₐ[K]Quot c :=
  (Standard.actual K).symm.trans b.φ

def actualClosedCanon85 : Mark (full W₀) (Quot c) :=
  PeriodFold.adjoined W₀ (actualClosedDiskLabel85 b)

def actualClosedPack85 : Pack K ((Standard.C (Local.BaseRing c) M).A K) :=
  (MarkedData.diskPack c).relabel (actualClosedDiskLabel85 b).symm

structure ActualClosedSide85 where
  input : BeforePeriod W₀ (Local.BaseRing c)
  path : Zigzag (Roll.L K b.U.mf) input.L
  over : (b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j).Over input.booth (actualClosedCanon85 b)
  ar : b.U.arInput b.φ
  ld : Model.dualityInput b.φ

/-- All ordinary third-projectivity is obtained from the same actual
comparison and its central five known modules. The external packet has
no third-projectivity or chosen period field. -/
def actualClosedSideOfCited85
    (result : Result c M) (mck : McKayClass K A)
    (cite : Cited W₀ (Local.BaseRing c))
    (path : Zigzag (Roll.L K b.U.mf) cite.L)
    (over : (b.U.exhibit b.φ b.match_disk path p hilb b.θ b.j).Over cite.booth (actualClosedCanon85 b))
    (ar : b.U.arInput b.φ) (ld : Model.dualityInput b.φ) :
    ActualClosedSide85 b p hilb where
  input := PeriodFold.Cited.attach (T:=Local.BaseRing c) cite
    (b.U.end_dimension b.q result b.match_disk p mck b.e)
  path := path
  over := over
  ar := ar
  ld := ld

namespace ActualClosedSide85

variable {b p hilb} (x : ActualClosedSide85 b p hilb)

def exhibit : Exhibit c x.input.L :=
  b.U.exhibit b.φ b.match_disk x.path p hilb b.θ b.j

abbrev nccr : OrdinaryNCCR W₀ (Local.BaseRing c) :=
  x.input.insert x.exhibit.period

theorem pinned (mck : McKayClass K A) (base : Block.RootCondition K) : x.exhibit.Pinned := by
  obtain ⟨q,hq⟩ := Odd.squares base (-1)
  rw [pow_two] at hq
  exact b.pinned p hilb x.path mck q hq

def duality (r : Result c M) :
    ResidueDual.Chart.Duality (build (separated c)) (Model.support b.φ) x.exhibit.source.actions :=
  b.U.duality b.φ b.match_disk x.path p hilb b.θ b.j
    (b.U.fromRegularity b.φ b.match_disk r x.ar x.ld)

theorem marked_booth (z : COS.H (full W₀) 0) :
    actualClosedDiskLabel85 b (fullH0 W₀ z) =
      x.exhibit.label.label (x.input.booth.xi.onH 0 z) :=
  (x.exhibit.over_iff x.input.booth (actualClosedCanon85 b)).mp x.over z

def coefficient (r : Result c M)
    (v : (balanced W₀).Choice) :
    ResidueDual.Chart.Duality (actualClosedPack85 b).chart
      (Model.support b.φ) (Kernel.actions v) :=
  BarRead.duality _ x.input.booth x.exhibit.period x.exhibit.label
    (actualClosedDiskLabel85 b) v (x.duality r) x.marked_booth

end ActualClosedSide85

#print axioms actualClosedCanon85
#print axioms actualClosedSideOfCited85
#print axioms ActualClosedSide85.pinned
#print axioms ActualClosedSide85.duality
#print axioms ActualClosedSide85.marked_booth
#print axioms ActualClosedSide85.coefficient
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
