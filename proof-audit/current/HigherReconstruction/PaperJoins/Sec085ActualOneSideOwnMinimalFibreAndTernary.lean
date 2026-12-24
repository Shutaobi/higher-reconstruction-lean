import HigherReconstruction.PaperJoins.Sec085ActualClosedSideWithoutLegacyMarkedData
import HigherReconstruction.PaperJoins.Sec085DirectActualAllMarkingsOwnMinimalTernary

/-! The actual one-side own minimal ternary, with the same closed side
coefficient. Separating this genuine carrier computation keeps each
original h-adjoined algebra's elaborate minimal-fibre type local.
The fibre is also constructed from the named LH input on THAT W.
No second cochain/model or coefficient is chosen. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
open GenericDoubleRoot Singular Ordered Odd ResidueDual ResidueDual.Series
open HigherReconstruction.HHPrimitive HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.Periodic PeriodFold
open HHPrimitive Simples Transfer Fibre.MF
open FiniteQuotient FiniteQuotient.Standard Transfer.GeometryMap Transfer.GeometryMap.Reduction
open PeifferBar PeifferBar.Adjoined PeifferBar.Adjoined.MinimalIngress PeifferLinear PeifferBridge TwoTerm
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
variable [Nontrivial ((Standard.C (Local.BaseRing c) M).A K)]
local notation "W₀" => closedActualW85 (K:=K) (c:=c) (M:=M)

def actualClosedMinimalFibre85 := Anchor.Local.Fibre (originalPeifferCoordinates51 W₀)

def actualClosedOwnLHFibre85 (lh : Anchor.Local.LHInput K) :
    actualClosedMinimalFibre85 (K:=K) (c:=c) (M:=M) :=
  originalPeifferLHFibre51 W₀ lh

variable {b : MarkedComparison s A D} {p : Presented D} {hilb : MOV.Hilbert D}
variable (x : ActualClosedSide85 b p hilb) (r : Result c M)
variable (u₁ : (balanced ((Standard.C (Local.BaseRing c) M).data K)).Choice)

theorem originalActualClosedSideOwnNormalizedTernary85
    {B : Type u} [Ring B] [Algebra K B] (J : Pack K B)
    (α : ((Standard.C (Local.BaseRing c) M).A K)≃ₐ[K]B)
    (F : actualClosedMinimalFibre85 (K:=K) (c:=c) (M:=M)) :
    (First.line W₀ (actualClosedPack85 b) (x.coefficient r u₁) u₁ J α :
      Set (FixedPhi.Ordinary.HH J.chart.actions 3)) =
      (actualClosedPack85 b).chart.phiStar J.chart α 3 ''
        (actualClosedPack85 b).chart.canonicalCyclic
          (originalLHActualTernaryCycle53 W₀ F (x.coefficient r u₁).coefficients) := by
  exact First.originalActualMinimalTernaryMarkedLineCarrier85 W₀
    (actualClosedPack85 b) (x.coefficient r u₁) u₁ J α F

#print axioms actualClosedOwnLHFibre85
#print axioms originalActualClosedSideOwnNormalizedTernary85
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Disk
end
