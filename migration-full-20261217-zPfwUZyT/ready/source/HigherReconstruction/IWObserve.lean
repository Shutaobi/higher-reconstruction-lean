import HigherReconstruction.IWWindow
import HigherReconstruction.IPActual

/-!
# Exactly when the temporary mark is the geometric one, and what follows without this equality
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

namespace Unmarked
variable {A G} (u : A.Unmarked G)

def alpha : (C R M).A k ≃ₐ[k] Stable R M :=
  Alignment.alpha ((C R M).data k) u.booth (A.point G u.path)

theorem match_iff : A.Over G u.path u.booth ↔
    u.alpha = (Standard.actual (T:=R) (M:=M) k).symm := by
  constructor
  · intro h
    exact (Alignment.unique ((C R M).data k) u.booth (A.point G u.path) _
      ((A.over_iff G u.path u.booth).mp h)).symm
  · intro h
    apply (A.over_iff G u.path u.booth).mpr
    intro x
    exact (congrArg (fun e : (C R M).A k ≃ₐ[k] Stable R M => e (fullH0 ((C R M).data k) x)) h.symm).trans
      (Alignment.alpha_apply ((C R M).data k) u.booth (A.point G u.path) x)

theorem unchanged (p : Represents ((C R M).data k) (Standard.target k A.locus.generator A.res)) :
    u.postnikov = p.line := u.read.independent p

end Unmarked

namespace Side
variable {A G} (i : A.Side G)

def drop : A.Unmarked G := ⟨i.transfer,i.bcl,i.L,i.booth,i.path,i.ar,i.ld⟩

theorem still_marked : i.drop.alpha = (Standard.actual (T:=R) (M:=M) k).symm :=
  i.drop.match_iff.mp i.marked

theorem still_same (s : (balanced ((C R M).data k)).Choice) :
    i.drop.postnikov = (i.onFull s).line := i.drop.unchanged (i.onFull s)

#print axioms drop
#print axioms still_marked
#print axioms still_same
end Side
#print axioms Unmarked.match_iff
#print axioms Unmarked.unchanged
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

