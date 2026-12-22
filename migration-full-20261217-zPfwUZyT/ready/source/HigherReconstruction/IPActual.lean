import HigherReconstruction.IPValue
import HigherReconstruction.IQDual

/-!
# The resulting map is on H⁻¹ itself and has the precise evaluation against the chosen Čech module
-/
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
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)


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

namespace Side
variable {A G} (i : A.Side G)
  (s : (balanced ((C R M).data k)).Choice)

def onFull :
    Represents ((C R M).data k) (Standard.target k A.locus.generator A.res) := by
  letI := A.active
  exact Represents.fromBalanced ((C R M).data k) (Standard.target k A.locus.generator A.res)
    ((i.coefficient s).relabel (Standard.actual k))

theorem on_negative (x : LinearMap.ker (balanced ((C R M).data k)).bd) :
    letI := A.active
    (i.onFull s).e (BarRead.negative ((C R M).data k) x) = (i.coefficient s).omega x := by
  letI := A.active
  change (i.coefficient s).omega ((BarRead.negative ((C R M).data k)).symm (BarRead.negative ((C R M).data k) x)) = _
  exact congrArg (i.coefficient s).omega ((BarRead.negative ((C R M).data k)).symm_apply_apply x)

theorem value_on_cycle (w : WordCycle ((C R M).data k)) :
    letI := A.active
    ∃ v : G.F.ZU k,
      i.unroll v = multiply (cls i.L 2 i.comparisons.period.y)
        (i.booth.xi.onH (-1) (cls (full ((C R M).data k)) (-1) (BarRead.word ((C R M).data k) w))) rfl ∧
      ∀ q : A.geometricChart.H,
        Omega.unwrap ((i.onFull s).e (cls (full ((C R M).data k)) (-1) (BarRead.word ((C R M).data k) w)))
          (A.geometricChart.cech q) = i.value v q := by
  letI := A.active
  let t := i.cycle s w
  refine ⟨Classical.choose t,(Classical.choose_spec t).1,fun q => ?_⟩
  let f := (i.onFull s).e
  let y := projectWord ((C R M).data k) w
  have b := (congrArg f (projectWord_mk ((C R M).data k) w).symm).trans (i.on_negative s y)
  exact (congrArg (fun g : Omega k A.pack.R => Omega.unwrap g (A.geometricChart.cech q)) b).trans
    ((Classical.choose_spec t).2 q)

#print axioms onFull
#print axioms on_negative
#print axioms value_on_cycle
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

