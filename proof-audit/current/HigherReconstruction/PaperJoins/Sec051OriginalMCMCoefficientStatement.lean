import HigherReconstruction.PaperJoins.Sec051OriginalMCMCechCentralizerTransport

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

section General
variable {k R B Λ : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (β : B ≃ₐ[k] W.words.fragment.H0) (t : R)

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 6200 in
/-- The original quotient, its ordinary marking, the unreduced algebra, and
the reduced algebra are parameters here merely to elaborate the record once.
The actual MCM statement below fixes every one of them. -/
structure OriginalCoefficientAtCech51 (D : Type u) [Ring D] [Algebra k D] where
  support : (centrePrincipal51 R B t).radical = centreJac51 R B
  geometric : Represents W P
  coefficient : Omega k P.R ≃ₗ[k] originalCechOmega51 k R B t
  fraction : ∀ (z : LinearMap.ker (balanced W).bd) (n : ℕ) (x : B),
    coefficient (geometric.e (fullHminus W z)) (Loc.layer t B n x) =
      Omega.unwrap (geometric.e (fullHminus W z)) (Parameter.slot (k:=k) n (P.chart.q (β x)))
  left : ∀ (a : W.words.fragment.H0) (x : COS.H (full W) (-1)),
    coefficient (geometric.e (multiply ((fullH0 W).symm a) x rfl)) =
      cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) (coefficient (geometric.e x))
  right : ∀ (x : COS.H (full W) (-1)) (a : W.words.fragment.H0),
    coefficient (geometric.e (multiply x ((fullH0 W).symm a) rfl)) =
      cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) (coefficient (geometric.e x))
  reduced : D ≃ₐ[k] P.R
  finite_case : Module.Finite k W.words.fragment.H0 →
    Subsingleton D ∧ Subsingleton (COS.H (full W) (-1)) ∧ Subsingleton (originalCechOmega51 k R B t)
  endRing : bothEnd51 k
      (fun a : W.words.fragment.H0 => cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)))
      (fun a : W.words.fragment.H0 => cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a))) ≃ₐ[k]
    Subalgebra.center k D
  normalization : ∀ (e : COS.H (full W) (-1) ≃ₗ[k] originalCechOmega51 k R B t),
    (∀ (a : W.words.fragment.H0) (x : COS.H (full W) (-1)), e (multiply ((fullH0 W).symm a) x rfl) =
      cechDualAct51 k R B t (LinearMap.mulRight R (β.symm a)) (e x)) →
    (∀ (x : COS.H (full W) (-1)) (a : W.words.fragment.H0), e (multiply x ((fullH0 W).symm a) rfl) =
      cechDualAct51 k R B t (LinearMap.mulLeft R (β.symm a)) (e x)) →
    ∃! c : (Subring.center D)ˣ, ∀ x : COS.H (full W) (-1),
      e x = coefficient ((Subring.centerCongr reduced.toRingEquiv
        (c : Subring.center D)) • geometric.e x)
end General

section Original
variable (k R M : Type u) [Field k] [CommRing R] [Algebra k R]
    [IsLocalRing R] [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]

abbrev originalDualLeft51 (t : R) (a : (Standard.C R M).A k) :
    Module.End k (originalCechOmega51 k R (Stable R M) t) :=
  cechDualAct51 k R (Stable R M) t (LinearMap.mulRight R ((Standard.actual k).symm a))

abbrev originalDualRight51 (t : R) (a : (Standard.C R M).A k) :
    Module.End k (originalCechOmega51 k R (Stable R M) t) :=
  cechDualAct51 k R (Stable R M) t (LinearMap.mulLeft R ((Standard.actual k).symm a))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1500000 in
/-- Proposition 5.1 on the actual full derived quotient, with the dual of the
unreduced one-parameter Čech cokernel (no regularity of the parameter assumed).
Comparison to the Ext-colimit notation for H¹_J is separate. -/
abbrev OriginalMCMCoefficientStatement51 (P : Pack k ((Standard.C R M).A k)) (t : R) :=
  OriginalCoefficientAtCech51 ((Standard.C R M).data k) P
    (Standard.actual k : Stable R M ≃ₐ[k] (Standard.C R M).A k) t
    (Clean R ((Standard.C R M).A k))
end Original

#print axioms OriginalMCMCoefficientStatement51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
