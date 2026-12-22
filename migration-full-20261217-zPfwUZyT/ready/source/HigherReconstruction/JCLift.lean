import HigherReconstruction.JCShare
import HigherReconstruction.JCIsolated

/-!
# Choice of an actual lift and separate fixed-mark criterion
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing
set_option maxRecDepth 6200
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 65000
variable {k R M : Type} [Field k] [CommRing R] [Algebra k R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)

open PCDual PCDual.Joint PCDual.Ordinary PCDual.Handoff PCDual.GZ.Jacobi
open Moser.AffineZariski
open Moser.InverseLimit (AffineNullstellensatz)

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
variable {A G} (i : A.Unmarked G)
variable {U N : Type} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] {B : Order k U N}
  [Algebra k B.S] [Module B.S N] [IsScalarTower k B.S U]
  [IsScalarTower B.S U N] [IsScalarTower k B.S N] {J : B.Model}
  (j : B.Unmarked J)
  (iw : NCCR.IW.Criterion k) 
  (cos : letI := A.active; COS.HasEnvelope i.transfer.M i.transfer.m)


variable [CharZero k] (φ : Stable R M ≃ₐ[k] Stable U N)
  (ch : ChevalleyOpen k) (nul : AffineNullstellensatz k)
  (brown : ¬ Isolated R → Single.Listed k (Stable R M))
  (a : ¬ Isolated R → FullPresentation M A.res)
  (b : ¬ Isolated U → FullPresentation N B.res)

include i j iw cos ch nul brown a b φ in
theorem choose_lift :
    ∃ ψ : (C R M).A k ≃ₐ[k] (C U N).A k,
      fullOver ((C R M).data k) ((C U N).data k) ψ ∧
      OneCurve.Origin φ ψ ∧ i.corresponds j ψ := by
  by_cases h : Isolated R
  · exact ⟨OneCurve.stated φ,i.isolated_lift j iw (rootCondition nul) cos (OneCurve.stated φ) h,
      ⟨fun _ => rfl,fun n => (n h).elim⟩,i.isolated_mark j (OneCurve.stated φ) h⟩
  · have h' : ¬ Isolated U := mt (OneCurve.shared A B φ).mpr h
    obtain ⟨z,hz⟩ := OneCurve.nonisolated φ ch nul A.res B.res (brown h) (a h) (b h')
    let ψ := induced ((C R M).data k) ((C U N).data k) z
    exact ⟨ψ,hz,⟨fun t => (h t).elim,fun _ => ⟨z,rfl⟩⟩,(i.higher j iw (rootCondition nul) cos ψ).mp hz⟩

include iw cos nul in
omit [CharZero k] in
theorem marked :
    fullOver ((C R M).data k) ((C U N).data k) (OneCurve.stated φ) ↔
      i.corresponds j (OneCurve.stated φ) :=
  i.higher j iw (rootCondition nul) cos (OneCurve.stated φ)

#print axioms choose_lift
#print axioms marked
end Unmarked
end Order
end HigherReconstruction.PeifferBar.Adjoined.Modifying

