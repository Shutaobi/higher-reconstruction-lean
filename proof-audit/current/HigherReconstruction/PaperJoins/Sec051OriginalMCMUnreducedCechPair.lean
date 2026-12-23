import HigherReconstruction.PaperJoins.Sec051OriginalMCMBothActions
import HigherReconstruction.PaperJoins.Sec051RepresentedUnreducedCechComponents

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM

open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Series.isLocal Series.isNoetherian Standard.stable_finite
universe u
variable {K S R M : Type u} [Field K]
    [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S]
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] [Algebra S R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] [Module S M] [IsScalarTower S R M]
    [Algebra K S] [Algebra K R] [Module K M] [IsScalarTower K S R]
    [IsScalarTower K S M] [IsScalarTower K R M] [IsAdicComplete (maximalIdeal R) R]
    (h : Hyp S R) (p : Depth.Parameters S 4) (depth : Depth.AtLeast R (Module.End R (R × M)) 3)
    (small : DimensionAtMostOne (singularPrimes R))
    (res : Function.Surjective (algebraMap K (R ⧸ maximalIdeal R)))
    {m n : ℕ} {F : Fibre.MF S h.w m n} (U : Fibre.Frame (h:=h) F M)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1500000 in
/-- The actual two-term Čech cokernel of the original stable algebra, not
mathlib's Ext-colimit definition. The *same* linear equivalence gives both
the native fraction readout and the full dual bimodule action. -/
theorem originalMCMUnreducedCechPair51
    (ar : Nontrivial ((Standard.C R M).A K) →
      U.AR (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
        (Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart)
    (ld : Nontrivial ((Standard.C R M).A K) →
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).Stacks
        (Matlis.Hull.build res)) :
    let l := originalMCMParameterLift51 K h p (Depth.generator depth) small res
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap K R)
    ∃ e : COS.H (full ((Standard.C R M).data K)) (-1) ≃ₗ[K]
        (Loc.H l.t (Stable R M) →ₗ[K] K),
      (∀ z n x, e z (Loc.layer l.t (Stable R M) n x) =
        Omega.unwrap ((originalMCMBothActions51 h p depth small res U ar ld).e z)
          (Parameter.slot (k:=K) n
            ((Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart.q x))) ∧
      ∀ (a b : Stable R M) z y,
        e (multiply (multiply ((fullH0 ((Standard.C R M).data K)).symm
          (Standard.actual K a)) z rfl)
          ((fullH0 ((Standard.C R M).data K)).symm (Standard.actual K b)) rfl) y =
        e z (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) y) := by
  let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
  let P := _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
  let Q := (Standard.source K L res).chart
  let β : Stable R M ≃ₐ[K] ((Standard.C R M).A K) := Standard.actual K
  let l := originalMCMParameterLift51 K h p (Depth.generator depth) small res
  let g := originalMCMBothActions51 h p depth small res U ar ld
  have mark (d : Stable R M) : P.chart.q (β d) = Q.q d :=
    congrArg Q.q (β.symm_apply_apply d)
  exact ⟨representedUnreducedCechEquiv51 ((Standard.C R M).data K) P Q l g,
    representedUnreducedCechFraction51 ((Standard.C R M).data K) P Q l g,
    representedUnreducedCechBoth51 ((Standard.C R M).data K) P Q l β mark g⟩

#print axioms originalMCMUnreducedCechPair51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
