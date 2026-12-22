import HigherReconstruction.IRPair
import HigherReconstruction.IQDual
import HigherReconstruction.D5GeoDGPath

/-!
# The comparison inputs needed away from zero, with no transfer or finite-global-dimension assumption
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

namespace Generator
variable (D : Generator k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  [Algebra k D.S] [Module D.S M] [IsScalarTower k D.S R]
  [IsScalarTower D.S R M] [IsScalarTower k D.S M]
  (G : D.Slice)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => D.pack.chart
set_option maxRecDepth 14000
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule

/-- The hypotheses used by Booth and by IW are independent. The former
is tested on honest even endomorphisms of the chosen presentation. -/
structure Citations where
  L : AlgebraDG k
  b : Booth (full ((C R M).data k)) L
  z : COS.Zigzag (Roll.L k G.F) L
  marked : ∀ x : G.F.ZE k,
    b.xi.onH 0 (cls (full ((C R M).data k)) 0 (BarRead.coeff ((C R M).data k) (Standard.push (G.U.act x)))) =
      z.equiv 0 ((Roll.classesE k G.F (i:=0) rfl).q x)
  ar : Depth.AtLeast R M 3 → Depth.AtLeast R G.U.syz 3 → D.ARAt G
  ld : D.LDAt

namespace Citations
variable {D G} (a : D.Citations G)

def point : Mark a.L (Stable R M) :=
  (Graded.path a.z).mark (Roll.mark ((G.U.even k).transport φ₀))

theorem label (y : COS.H (full ((C R M).data k)) 0) :
    (Standard.actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) y) = a.point.label (a.b.xi.onH 0 y) := by
  let α := Standard.actual (T:=R) (M:=M) k
  obtain ⟨x,hx⟩ := (G.U.even k).classes.onto (α.symm (fullH0 ((C R M).data k) y))
  let v := cls (full ((C R M).data k)) 0 (BarRead.coeff ((C R M).data k) (Standard.push (G.U.act x)))
  have he : v = y := by
    apply (fullH0 ((C R M).data k)).injective
    exact (BarRead.coeff_mk ((C R M).data k) (Standard.push (G.U.act x))).trans
      ((Standard.actual_mk k (G.U.act x)).symm.trans
        ((congrArg α hx).trans (α.apply_symm_apply _)))
  have eq : a.b.xi.onH 0 y = a.z.equiv 0 ((Roll.classesE k G.F (i:=0) rfl).q x) :=
    (congrArg (a.b.xi.onH 0) he.symm).trans (a.marked x)
  rw [eq]
  exact hx.symm.trans (Roll.marked ((G.U.even k).transport φ₀) (Graded.path a.z) x).symm

def period : Period a.L := (Graded.path a.z).period (Roll.period k G.F)

def duality (h : Nontrivial M) (s : (balanced ((C R M).data k)).Choice) :
    ResidueDual.Chart.Duality D.target.chart D.geometricChart (Kernel.actions s) := by
  letI := h
  letI := Standard.nonzero k D.noFree
  exact BarRead.duality ((C R M).data k) a.b a.period a.point (Standard.actual (T:=R) (M:=M) k).symm
    s (G.U.foldedDuality (Graded.path a.z) φ₀ Q₀ D.res (D.input G (a.ar (D.pair G h).1 (D.pair G h).2.1) a.ld)) a.label

def represents (h : Nontrivial M) : Represents ((C R M).data k) D.target := by
  letI := h
  letI := Standard.nonzero k D.noFree
  let s := Classical.choice (balanced ((C R M).data k)).choices_exist
  exact Represents.fromBalanced ((C R M).data k) D.target (a.duality h s)

#print axioms point
#print axioms label
#print axioms period
#print axioms duality
#print axioms represents
end Citations
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

