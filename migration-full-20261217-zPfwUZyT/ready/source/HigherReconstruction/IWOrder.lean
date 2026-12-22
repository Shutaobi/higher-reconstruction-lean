import HigherReconstruction.IVReturn
import HigherReconstruction.IOFixed

/-!
# A temporary label used only to read the odd coefficient; the ordinary maps themselves are unchanged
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

structure Unmarked where
  transfer : letI := A.active; NCCR.Transfer (presentation ((C R M).data k))
  bcl : letI := A.active; NCCR.Restriction (presentation ((C R M).data k)) ((C R M).read k)
  L : AlgebraDG k
  booth : Booth (full ((C R M).data k)) L
  path : COS.Zigzag (Roll.L k G.F) L
  ar : A.ARAt G
  ld : A.LDAt

namespace Unmarked
variable {A G} (i : A.Unmarked G)

def comparisons : A.ComparisonsAt := by
  letI := A.active
  exact
    { transfer := i.transfer
      bcl := i.bcl
      L := i.L
      booth := i.booth
      period := (A.orbit G i.path).reverse }

abbrev temporary := Alignment.temporary ((C R M).data k) i.booth (A.point G i.path) A.pack

def coefficient (s : (balanced ((C R M).data k)).Choice) :
    ResidueDual.Chart.Duality i.temporary.chart A.geometricChart (Kernel.actions s) := by
  letI := A.active
  exact Alignment.inChart ((C R M).data k) i.booth (A.orbit G i.path) (A.point G i.path)
    A.pack (A.folded G i.path i.ar i.ld) s

def normal (s : (balanced ((C R M).data k)).Choice) :
    Represents ((C R M).data k) (Standard.target k A.locus.generator A.res) := by
  letI := A.active
  exact Alignment.returned ((C R M).data k) (Standard.target k A.locus.generator A.res)
    i.booth (A.orbit G i.path) (A.point G i.path) A.pack (A.folded G i.path i.ar i.ld) s

def stage (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k) :
    letI := A.active
    COS.ThreeData (presentation ((C R M).data k)) := by
  letI := A.active
  let s := Classical.choice (balanced ((C R M).data k)).choices_exist
  exact Adjoined.three ((C R M).data k) R (i.coefficient s) (A.inputs iw i.comparisons) roots A.res

theorem same_transfer (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k) :
    letI := A.active
    (i.stage iw roots).M = i.transfer.M := rfl

theorem same_seed (s : (balanced ((C R M).data k)).Choice) : (i.coefficient s).seed = A.hull.seed := rfl

#print axioms comparisons
#print axioms temporary
#print axioms coefficient
#print axioms normal
#print axioms stage
#print axioms same_transfer
#print axioms same_seed
end Unmarked
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

