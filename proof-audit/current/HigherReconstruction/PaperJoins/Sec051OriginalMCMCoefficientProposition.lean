import HigherReconstruction.PaperJoins.Sec051OriginalMarkedCechRecordAssembly

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open FiniteQuotient.Recognition FiniteQuotient.Recognition.Periodic
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport CechSupport.Lift.OriginalReductionPC
attribute [local instance] Standard.stable_finite Series.isLocal Series.isNoetherian cechKModule51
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
/-- Proposition 5.1 for the same original M and the actual cutoff parameter.
Only the indicated local duality and AR citations are accepted from outside;
the finite case and the native actions are not supplied as hypotheses. -/
def originalMCMCoefficientProposition51
    (ar : Nontrivial ((Standard.C R M).A K) →
      U.AR (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M)
        (Standard.source K (originalMCMFreeLocus51 h p (Depth.generator depth) small) res).chart)
    (ld : Nontrivial ((Standard.C R M).A K) →
      (originalMCMParameterLift51 K h p (Depth.generator depth) small res).Stacks
        (Matlis.Hull.build res)) :
    let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
    let P : Pack K ((Standard.C R M).A K) :=
      _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
    let l := originalMCMParameterLift51 K h p (Depth.generator depth) small res
    OriginalMCMCoefficientStatement51 K R M P l.t := by
  let L := originalMCMFreeLocus51 h p (Depth.generator depth) small
  let P : Pack K ((Standard.C R M).A K) :=
    _root_.HigherReconstruction.FiniteQuotient.Standard.target K L res
  let β : Stable R M ≃ₐ[K] ((Standard.C R M).A K) := Standard.actual K
  let Q : Parameter K (Stable R M) P.R := (Standard.source K L res).chart
  let l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[K] Stable R M) Q :=
    originalMCMParameterLift51 K h p (Depth.generator depth) small res
  let g : Represents ((Standard.C R M).data K) P :=
    originalMCMBothActions51 h p depth small res U ar ld
  let red : Clean R ((Standard.C R M).A K) ≃ₐ[K] P.R := Standard.derivedSide K L res
  have mark (x : Stable R M) : P.chart.q (β x) = Q.q x :=
    congrArg Q.q (β.symm_apply_apply x)
  have hfinite : Module.Finite K ((Standard.C R M).A K) →
      Subsingleton (Clean R ((Standard.C R M).A K)) ∧ Subsingleton (Omega K P.R) := by
    intro hf
    letI : Module.Finite K ((Standard.C R M).A K) := hf
    exact originalFiniteCoefficient51 K h p (Depth.generator depth) small res
  exact originalCoefficientAtCechOfMarked51
    (W:=((Standard.C R M).data K)) (P:=P) (Q:=Q) (β:=β) (l:=l)
    (mark:=mark) (g:=g) (red:=red)
    (support:=originalMCMUnreducedCentreSupport51 K h p (Depth.generator depth) small res)
    (finite:=hfinite) (endom:=originalMCMCoefficientEnd51 K h p (Depth.generator depth) small res)

#print axioms originalMCMCoefficientProposition51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
