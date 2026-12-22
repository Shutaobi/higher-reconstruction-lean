import HigherReconstruction.KNNatural
import HigherReconstruction.KIGate

/-! When the actual probe squares commute, OnCokernels is a theorem, for the single constructed aligned generator. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
universe u
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]





open ResidueDual ResidueDual.Series Fibre Fibre.Frame Odd
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite

namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k A.S] [Module A.S M] [IsScalarTower k A.S R]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule



namespace OnQuotient
variable {A G} {K : Cat.Perfect.{u,u+1} k}
  {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
  {e : V ≃ₗ[R] (R × M)} (r : OnQuotient A G K e)
  (n₀ : r.orlov.Natural r.free.image G.F)

/-- This choice need not coincide with any particular unmarked zigzag. -/
def aligned : AtGenerator A G K e :=
  ⟨r.free,(r.orlov.marked_module r.free.image G.U n₀).choose,
    r.kadeishvili,r.bcl,r.ar,r.dual⟩

theorem aligned_cokernels : (r.aligned n₀).OnCokernels :=
  (r.orlov.marked_module r.free.image G.U n₀).choose_spec

theorem aligned_label (h : r.free.onCoefficients) :
    (r.aligned n₀).raw.alpha = (Standard.actual (T:=R) (M:=M) k).symm :=
  (r.aligned n₀).label h (r.aligned_cokernels n₀)

def aligned_side (h : r.free.onCoefficients) : A.Side G :=
  (r.aligned n₀).side h (r.aligned_cokernels n₀)

theorem aligned_drop (h : r.free.onCoefficients) :
    (r.aligned_side n₀ h).drop = (r.aligned n₀).raw := rfl

#print axioms aligned
#print axioms aligned_cokernels
#print axioms aligned_label
#print axioms aligned_side
#print axioms aligned_drop
end OnQuotient

end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
