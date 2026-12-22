import HigherReconstruction.IRGenerator
import HigherReconstruction.IMLocal

/-!
# Build the actual module, syzygy and duality terms only in the nonzero case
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
variable (D : Generator k R M) [Module.Finite R M]

structure Slice (D : Generator k R M) [Module D.S M] where
  m : ℕ
  n : ℕ
  F : Fibre.MF D.S D.eqn.w m n
  U : Fibre.Frame (h:=D.eqn) F M

variable [Module D.S M] [IsScalarTower D.S R M]

theorem exists_slice (h : Nontrivial M) : Nonempty D.Slice := by
  letI := h
  obtain ⟨p,q,r,mx,_,d,_⟩ := D.sequence
  have hm : Depth.AtLeast R M 3 :=
    ⟨[r,q,p],rfl,mx,Depth.Trace.regular_of_weak mx d⟩
  obtain ⟨m,n,⟨e⟩⟩ := mcm_presentation D.eqn D.sys hm
  obtain ⟨b,first⟩ := D.eqn.pair e
  exact ⟨⟨m,n,⟨b.B,b.A,b.BA,b.AB⟩,⟨e,first⟩⟩⟩

def slice (h : Nontrivial M) : D.Slice := Classical.choice (D.exists_slice h)

omit [Module.Finite R M] in
theorem four_three (G : D.Slice) : G.U.FourThree := by
  obtain ⟨p,q,r,mx,e,d,_⟩ := D.sequence
  exact G.U.fourThree_of_regular mx d e

variable [Module k M] [IsScalarTower k R M] [IsAdicComplete (maximalIdeal R) R]
  [Algebra k D.S] [IsScalarTower k D.S R] [IsScalarTower k D.S M] (G : D.Slice)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => D.pack.chart
set_option maxRecDepth 8200
set_option synthInstance.maxHeartbeats 170000

def hull := Matlis.Hull.build D.res
abbrev ARAt := G.U.AR φ₀ Q₀
abbrev LDAt := LD φ₀ Q₀ D.res D.hull
abbrev geometricChart := supportChart φ₀ Q₀ D.res

theorem reduction : G.U.ReducedDual φ₀ Q₀ := by
  obtain ⟨t,ht,e⟩ := D.X_origin
  exact G.U.reducedDual φ₀ Q₀ t ht e

def input (ar : D.ARAt G) (ld : D.LDAt) :
    G.U.IWInput φ₀ Q₀ D.res :=
  G.U.byCitations φ₀ Q₀ D.res (D.four_three G) (D.reduction G) ar ld.calculated

#print axioms exists_slice
#print axioms slice
#print axioms four_three
#print axioms reduction
#print axioms input
end Generator

end HigherReconstruction.PeifferBar.Adjoined.Modifying

