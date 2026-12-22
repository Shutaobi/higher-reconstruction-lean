import HigherReconstruction.IKReady
import HigherReconstruction.PeifferNCCRCriterion

/-!
# The actual fixed-map lift for two hypersurface orders, retaining the specified φ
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


open HHArityCone Rebase HHBarMap HHBarMap.DGSide PeifferLinear PeifferBridge TwoTerm ResidueDual Series
attribute [local instance] Series.isLocal Series.isNoetherian Corner.finite
namespace Order
variable (A : Order k R M) [Module.Finite R M] [Module k M] [IsScalarTower k R M]
  [IsAdicComplete (maximalIdeal R) R]
  {s : (balanced ((C R M).data k)).Choice}
  {C₁ : ResidueDual.Chart k (Standard.source k A.locus.generator A.res).R}
  (p : ResidueDual.Chart.Duality (Standard.source k A.locus.generator A.res).chart
    C₁ (pull (actual k) (Kernel.actions s)))
  (a : A.ComparisonsAt) (iw : NCCR.IW.Criterion k) (roots : Block.RootCondition k)
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 125000

variable {U N : Type u} [CommRing U] [Algebra k U] [IsLocalRing U]
  [IsNoetherianRing U] [IsDomain U] [AddCommGroup N] [Module U N]
  [Module.Finite U N] [Module k N] [IsScalarTower k U N]
  [IsAdicComplete (maximalIdeal U) U] (B : Order k U N)
  {t : (balanced ((C U N).data k)).Choice}
  {C₂ : ResidueDual.Chart k (Standard.source k B.locus.generator B.res).R}
  (q : ResidueDual.Chart.Duality (Standard.source k B.locus.generator B.res).chart
    C₂ (pull (actual k) (Kernel.actions t)))
  (b : B.ComparisonsAt)
  (cos : letI := A.active; COS.HasEnvelope a.transfer.M a.transfer.m)
  (φ : (C R M).A k ≃ₐ[k] (C U N).A k)
  (u₁ : (balanced ((C R M).data k)).Choice)
  (u₂ : (balanced ((C U N).data k)).Choice)

include p q a b iw roots cos in
theorem window :
    letI := A.active
    letI := B.active
    fullOver ((C R M).data k) ((C U N).data k) φ ↔ windowOver ((C R M).data k) ((C U N).data k) φ := by
  letI := A.active
  letI := B.active
  exact full_iff_window ((C R M).data k) ((C U N).data k) φ (A.stage p a iw roots) (B.stage q b iw roots) roots R A.res cos

include a b iw roots cos in
theorem fixed :
    letI := A.active
    letI := B.active
    fullOver ((C R M).data k) ((C U N).data k) φ ↔
    EqualCyclic ((C R M).data k) ((C U N).data k) φ (Standard.target k A.locus.generator A.res)
      (Standard.target k B.locus.generator B.res) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂ := by
  letI := A.active
  letI := B.active
  exact (A.window p a iw roots B q b cos φ).trans
    (first_pack ((C R M).data k) ((C U N).data k) φ (Standard.target k A.locus.generator A.res)
      (Standard.target k B.locus.generator B.res) (p.relabel (actual k)) (q.relabel (actual k)) u₁ u₂)

#print axioms window
#print axioms fixed
end Order

end HigherReconstruction.PeifferBar.Adjoined.Modifying

