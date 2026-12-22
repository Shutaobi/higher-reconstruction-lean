import HigherReconstruction.INModel

/-!
# The exact H⁰ condition is detected on actual even cochain representatives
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
variable (A : Order k R M) [Module k M] [IsScalarTower k R M]
  [Algebra k A.S] [Module A.S M]
  [IsScalarTower A.S R M] [IsScalarTower k A.S M]
  (G : A.Model)

local notation "φ₀" => (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M)
local notation "Q₀" => A.pack.chart
set_option maxRecDepth 7400
set_option synthInstance.maxHeartbeats 160000

open HHBarMap HHBarMap.DGSide PeriodFold MF PeifferLinear PeifferBridge TwoTerm
attribute [local instance] Period.totalRing Period.totalAlg Period.totalModule
  Period.foldRing Period.foldAlg Period.foldModule
variable {L : AlgebraDG k} (z : COS.Zigzag (Roll.L k G.F) L)

variable (b : Booth (full ((C R M).data k)) L)

/-- Block insertion of an actual lift on M into the raw h-adjoined
algebra; no choice of quotient section or primitive idempotents. -/
def inserted (x : G.F.ZE k) : COS.H (full ((C R M).data k)) 0 :=
  cls (full ((C R M).data k)) 0 (BarRead.coeff ((C R M).data k) (Standard.push (G.U.act x)))

theorem inserted_eq (x : G.F.ZE k) :
    (Standard.actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) (A.inserted G x)) = (G.U.even k).classes.q x := by
  apply (Standard.actual (T:=R) (M:=M) k).injective
  exact ((Standard.actual (T:=R) (M:=M) k).apply_symm_apply _).trans
    ((BarRead.coeff_mk ((C R M).data k) (Standard.push (G.U.act x))).trans
     (Standard.actual_mk k (G.U.act x)).symm)

theorem inserted_onto : Function.Surjective (A.inserted G) := by
  intro x
  obtain ⟨a,ha⟩ := (G.U.even k).classes.onto ((Standard.actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x))
  exact ⟨a,(fullH0 ((C R M).data k)).injective ((Standard.actual (T:=R) (M:=M) k).symm.injective ((A.inserted_eq G a).trans ha))⟩

/-- Compatibility tested only on a chain endomorphism and its induced
endomorphism of the specified cokernel. -/
def Over : Prop := ∀ x : G.F.ZE k,
    b.xi.onH 0 (A.inserted G x) = z.equiv 0 ((Roll.classesE k G.F (i:=0) rfl).q x)

theorem over_iff : A.Over G z b ↔ ∀ x : COS.H (full ((C R M).data k)) 0,
    (Standard.actual (T:=R) (M:=M) k).symm (fullH0 ((C R M).data k) x) = (A.point G z).label (b.xi.onH 0 x) := by
  constructor
  · intro h x
    obtain ⟨a,rfl⟩ := A.inserted_onto G x
    rw [h a,A.point_eq,A.inserted_eq]
  · intro h a
    apply (A.point G z).label.injective
    rw [← h,A.inserted_eq,A.point_eq]

#print axioms inserted_eq
#print axioms inserted_onto
#print axioms over_iff
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

