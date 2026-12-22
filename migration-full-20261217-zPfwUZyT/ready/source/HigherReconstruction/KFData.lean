import HigherReconstruction.KAPack
import HigherReconstruction.KEFrame
import HigherReconstruction.IXGenerated

/-! Actual inputs with the literal Booth comparison and a zigzag using ΓM alone. -/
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



/-- The unrolling comparison is with ΓM as it actually occurs in the chosen
enhancement. No end-algebra comparison from the free generator to ΓM appears
among the hypotheses. -/
structure AtGenerator (K : Cat.Perfect.{u,u+1} k)
    {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (e : V ≃ₗ[R] (R × M)) where
  free : FreeComponent K e
  unroll : COS.Zigzag (Roll.L k G.F) (free.sg.B.endDG (free.Γ M))
  kadeishvili : letI := A.active; NCCR.Input ((C R M).data k)
  bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k)
  ar : A.ARAt G
  dual : A.stacksAt

namespace AtGenerator
variable {A G} {K : Cat.Perfect.{u,u+1} k}
  {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
  {e : V ≃ₗ[R] (R × M)} (r : AtGenerator A G K e)

def path : COS.Zigzag (Roll.L k G.F) r.free.endpoint :=
  r.free.fromReduced r.unroll

def input : A.ActualInputs G :=
  ⟨r.kadeishvili,r.bcl,r.free.endpoint,r.free.booth,r.path,r.ar,r.dual⟩

def raw : A.Unmarked G := r.input.unmarked

theorem recovered (j : ℤ) (x : COS.H (Roll.L k G.F) j) :
    r.free.comparisonAt.target.equiv j (r.path.equiv j x) = r.unroll.equiv j x :=
  r.free.fromReduced_H r.unroll j x

#print axioms path
#print axioms input
#print axioms raw
#print axioms recovered
end AtGenerator

end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
