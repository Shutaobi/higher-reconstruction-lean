import HigherReconstruction.IVReturn
import HigherReconstruction.ISEndpoint

/-!
# Section 5.2 with no compatibility axiom between Booth and any chosen matrix factorization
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

/-- No identification on the degree-zero map is requested.
The comparison and the frame independently name the ordinary algebra. -/
structure Unmarked where
  L : AlgebraDG k
  b : Booth (full ((C R M).data k)) L
  z : COS.Zigzag (Roll.L k G.F) L
  ar : Depth.AtLeast R M 3 → Depth.AtLeast R G.U.syz 3 → D.ARAt G
  ld : D.LDAt

namespace Unmarked
variable {D G} (a : D.Unmarked G)

def point : Mark a.L (Stable R M) :=
  (Graded.path a.z).mark (Roll.mark ((G.U.even k).transport φ₀))

def period : Period a.L := (Graded.path a.z).period (Roll.period k G.F)

def normal (h : Nontrivial M) : Represents ((C R M).data k) D.target := by
  letI := h
  letI := Standard.nonzero k D.noFree
  let s := Classical.choice (balanced ((C R M).data k)).choices_exist
  exact Alignment.returned ((C R M).data k) D.target a.b a.period a.point D.pack
    (G.U.foldedDuality (Graded.path a.z) φ₀ Q₀ D.res
      (D.input G (a.ar (D.pair G h).1 (D.pair G h).2.1) a.ld)) s

end Unmarked

def Inputs : Prop := ∀ h : Nontrivial M, Nonempty (D.Unmarked (D.slice h))

theorem without_mark (c : D.Inputs) : Nonempty (Represents ((C R M).data k) D.target) := by
  rcases subsingleton_or_nontrivial M with z|h
  · exact (zero_module D.noFree D.target z).2.2.2.1
  · exact ⟨(Classical.choice (c h)).normal h⟩

theorem ignore (c : D.Sources) : D.Inputs := by
  intro h
  let t := Classical.choice (c h)
  exact ⟨⟨t.L,t.b,t.z,t.ar,t.ld⟩⟩

theorem automatic (h : Subsingleton M) : D.Inputs := by
  intro t
  exact False.elim (not_subsingleton M h)

#print axioms Unmarked.normal
#print axioms Inputs
#print axioms without_mark
#print axioms ignore
#print axioms automatic
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

