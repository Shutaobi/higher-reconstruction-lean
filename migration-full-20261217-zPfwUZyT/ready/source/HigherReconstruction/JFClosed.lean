import HigherReconstruction.JFOrder

/-!
# §7.4 the actual chosen summand forces singularity of the closed point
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
variable {R M : Type u} [CommRing R]
  [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
  [AddCommGroup M] [Module R M]
local notation "Γ" => Module.End R (R × M)
local notation "V" => R × M
local notation "Vᵛ" => Module.Dual R (R × M)



namespace OneCurve.Push
open ResidueDual.Series
variable (p : Push R M)
  {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
  [Algebra S R] (s : Depth.Parameters S 4) (h : Hyp S R)
  (k : Type u) [Field k] [Algebra k R] [Module k M] [IsScalarTower k R M]

include p in
omit [IsNoetherianRing R] [IsDomain R] in
theorem supportsClosed :
    supportIdeal R ((C R M).A k) ≤ maximalIdeal R := by
  letI := p.finite
  letI := p.indecomp.1
  letI := Standard.nonzero k p.noFree
  intro a ha
  change algebraMap R ((C R M).A k) a = 0 at ha
  intro u
  exact (u.map (algebraMap R ((C R M).A k))).ne_zero ha

include p s h k in
theorem closedSingular : ¬ regularSystem (maximalIdeal R) := by
  letI := p.finite
  intro reg
  exact (support_iff k (maximalIdeal R) (M:=M)).mp (p.supportsClosed k)
    (free_generator h s p.mcm _ ((regular_iff_system _).mpr reg))

#print axioms supportsClosed
#print axioms closedSingular
end OneCurve.Push
end HigherReconstruction.PeifferBar.Adjoined.Modifying

