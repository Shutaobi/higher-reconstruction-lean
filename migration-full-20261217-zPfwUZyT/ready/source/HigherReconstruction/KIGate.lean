import HigherReconstruction.KIBRTV
import HigherReconstruction.KFReal
import HigherReconstruction.KFCokernel

/-! Literal NCCR component: object-pointed BRTV/Orlov suffices for the dg zigzag. -/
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




structure OnQuotient (K : Cat.Perfect.{u,u+1} k)
    {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
    (e : V ≃ₗ[R] (R × M)) where
  free : FreeComponent K e
  orlov : ProbeModel.Orlov A.eqn free.sg free.Γ
  kadeishvili : letI := A.active; NCCR.Input ((C R M).data k)
  bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k)
  ar : A.ARAt G
  dual : A.stacksAt

namespace OnQuotient
variable {A G} {K : Cat.Perfect.{u,u+1} k}
  {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
  {e : V ≃ₗ[R] (R × M)} (r : OnQuotient A G K e)

def generator : AtGenerator A G K e :=
  ⟨r.free,r.orlov.atModule G.U r.free.image,r.kadeishvili,r.bcl,r.ar,r.dual⟩

theorem at_cokernel (j : ℤ) (x : COS.H (Roll.L k G.F) j) :
    letI := ProbeModel.modR A.eqn (ProbeModel.X G.F)
    letI := ProbeModel.finR A.eqn (ProbeModel.X G.F)
    r.free.sg.B.cohom (r.free.Γ M) (r.free.Γ M) j
      (r.free.comparisonAt.target.equiv j (r.generator.path.equiv j x)) =
      (ProbeModel.Orlov.identify G.U r.free.image).transport j
        (r.free.sg.B.cohom _ _ j ((r.orlov.unroll G.F).equiv j x)) := by
  rw [show r.free.comparisonAt.target.equiv j (r.generator.path.equiv j x) =
    r.generator.unroll.equiv j x from r.generator.recovered j x]
  exact r.orlov.action G.U r.free.image j x

#print axioms generator
#print axioms at_cokernel
end OnQuotient
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
