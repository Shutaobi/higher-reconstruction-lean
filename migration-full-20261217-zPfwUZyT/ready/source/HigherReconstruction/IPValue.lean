import HigherReconstruction.IPRaise

/-!
# The pairing on an arbitrary h-cycle is evaluated on an actual lifted odd cycle, not an abstract bimodule iso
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

abbrev WordCycle {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ) :=
  W.words.fragment.Z

def projectWord {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ) (w : WordCycle W) :
    LinearMap.ker (balanced W).bd := W.words.fragment.projectCycles w

theorem projectWord_mk {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
    [Nontrivial W.words.fragment.H0] (w : WordCycle W) :
    BarRead.negative W (projectWord W w) = cls (full W) (-1) (BarRead.word W w) :=
  BarRead.negative_mk W w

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

/-- The chosen contraction-algebra functional on a representative of
the stable class. The first component descends via the actual free
presentation of M. -/
def value (v : G.F.ZU k) (q : A.geometricChart.H) : k :=
  A.hull.seed.ell (i.ld.duality ((i.ar (A.reduction G)).iw
    (Through.descend (G.U.oddAct G.U.opposite v))) q)

theorem evaluate (x : LinearMap.ker (balanced ((C R M).data k)).bd) (v : G.F.ZU k)
    (e : i.raiseClass x = i.unroll v) (q : A.geometricChart.H) :
    Omega.unwrap (((i.coefficient s).relabel (Standard.actual k)).omega x)
      (A.geometricChart.cech q) = i.value v q := by
  rw [i.same_relabel,ResidueDual.Chart.Duality.evaluate,i.odd_eq x v e]
  exact congrArg (fun f => A.hull.seed.ell (f q)) (A.folded_ext G i.path i.ar i.ld v)

theorem cycle (w : WordCycle ((C R M).data k)) :
    letI := A.active
    ∃ v : G.F.ZU k,
      i.unroll v = multiply (cls i.L 2 i.comparisons.period.y)
        (i.booth.xi.onH (-1) (cls (full ((C R M).data k)) (-1) (BarRead.word ((C R M).data k) w))) rfl ∧
      ∀ q : A.geometricChart.H,
        Omega.unwrap (((i.coefficient s).relabel (Standard.actual k)).omega
          (projectWord ((C R M).data k) w)) (A.geometricChart.cech q) = i.value v q := by
  letI := A.active
  let x := projectWord ((C R M).data k) w
  let t := i.represented x
  refine ⟨Classical.choose t,(Classical.choose_spec t).symm.trans ?_,i.evaluate s x _ (Classical.choose_spec t)⟩
  exact (i.raise_eq x).trans
    (congrArg (fun u => multiply (cls i.L 2 i.comparisons.period.y) (i.booth.xi.onH (-1) u) rfl)
      (projectWord_mk ((C R M).data k) w))

#print axioms value
#print axioms evaluate
#print axioms cycle
end Side
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

