import HigherReconstruction.IRSlice

/-!
# The IW pair (M,ΩM) consists of actual nonzero maximal Cohen–Macaulay modules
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

omit [IsAdicComplete (maximalIdeal R) R] in
theorem nonzero_shift (h : Nontrivial M) : Nontrivial G.U.syz := by
  letI := h
  letI := Standard.nonzero k D.noFree
  letI : Nontrivial (Stable R M) :=
    (Standard.actual (T:=R) (M:=M) k).symm.injective.nontrivial
  letI : Nontrivial (Stable R G.U.syz) := (G.U.shift k).injective.nontrivial
  rcases subsingleton_or_nontrivial G.U.syz with hz | nz
  · letI := hz
    have e : (1 : Module.End R G.U.syz) = 0 := LinearMap.ext (fun _ => hz.elim _ _)
    have eq := congrArg (Ideal.Quotient.mk (freeIdeal R G.U.syz)) e
    rw [map_one,map_zero] at eq
    exact False.elim (one_ne_zero eq)
  · exact nz

omit [IsAdicComplete (maximalIdeal R) R] in
theorem pair (h : Nontrivial M) :
    Depth.AtLeast R M 3 ∧ Depth.AtLeast R G.U.syz 3 ∧
    Depth.AtLeast R (Module.End R M) 3 := by
  letI := h
  letI := D.nonzero_shift G h
  obtain ⟨p,q,r,mx,reg,d,e⟩ := D.sequence
  have all := Depth.Trace.retract (Depth.insert R M) _ (Depth.split_end R M) _ reg
  have base := Depth.Trace.retract (LinearMap.inl R R M) (LinearMap.fst R R M) rfl _ all
  have weak : Depth.Weak G.U.syz [r,q,p] :=
    Depth.step G.U.cover r [q,p] d.1 (Depth.free _ base)
  exact ⟨⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx d⟩,
    ⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx weak⟩,
    ⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx e⟩⟩

#print axioms nonzero_shift
#print axioms pair
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

