import HigherReconstruction.KFData
import HigherReconstruction.IWObserve

/-! Optional fixed mark, obtained from the two functorialities on actual coefficients and cokernels. -/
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



namespace AtGenerator
variable {A G} {K : Cat.Perfect.{u,u+1} k}
  {V : Type u} [AddCommGroup V] [Module R V] [Module.Finite R V]
  {e : V ≃ₗ[R] (R × M)} (r : AtGenerator A G K e)

/-- The endomorphism on a matrix factorization induces the stated
endomorphism on its actual cokernel M. No claim is made for an unmarked
Morita equivalence without this compatibility. -/
def OnCokernels : Prop := ∀ y : G.F.ZE k,
  (r.free.sg.B.cohom (r.free.Γ M) (r.free.Γ M) 0
    (r.unroll.equiv 0 ((Roll.classesE k G.F (i:=0) rfl).q y))).val =
      r.free.image.map (G.U.act y)

theorem over (h : r.free.onCoefficients) (g : r.OnCokernels) :
    A.Over G r.path r.free.booth := by
  intro y
  apply (r.free.comparisonAt.target.equiv 0).injective
  apply (r.free.sg.B.cohom (r.free.Γ M) (r.free.Γ M) 0).injective
  rw [r.recovered,r.free.zero_read h,A.inserted_eq]
  apply Subtype.ext
  exact (r.free.image.stable_mk r.free.free (G.U.act y)).trans (g y).symm

theorem label (h : r.free.onCoefficients) (g : r.OnCokernels) :
    r.raw.alpha = (Standard.actual (T:=R) (M:=M) k).symm :=
  r.raw.match_iff.mp (r.over h g)

def side (h : r.free.onCoefficients) (g : r.OnCokernels) : A.Side G := by
  letI := A.active
  exact ⟨r.raw.transfer,r.raw.bcl,r.free.endpoint,r.free.booth,r.path,
    r.over h g,r.raw.ar,r.raw.ld⟩

theorem side_unmarked (h : r.free.onCoefficients) (g : r.OnCokernels) :
    (r.side h g).drop = r.raw := rfl

#print axioms over
#print axioms label
#print axioms side
#print axioms side_unmarked
end AtGenerator

end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying
