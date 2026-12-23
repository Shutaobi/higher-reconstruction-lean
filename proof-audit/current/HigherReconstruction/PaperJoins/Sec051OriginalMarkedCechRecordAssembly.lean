import HigherReconstruction.PaperJoins.Sec051OriginalMCMCoefficientStatement
import HigherReconstruction.PaperJoins.Sec051OriginalMCMIntrinsicCechSides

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

variable {k R M Λ D : Type u} [Field k] [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (Q : Parameter k (Stable R M) P.R) (β : Stable R M ≃ₐ[k] W.words.fragment.H0)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) Q)
    (mark : ∀ d, P.chart.q (β d) = Q.q d) (g : Represents W P)
    (red : D ≃ₐ[k] P.R)

set_option maxHeartbeats 750000 in
include mark g in
private theorem originalFractionAtMarkedLayer51
    (v : COS.H (full W) (-1)) (n : ℕ) (x : Stable R M) :
    (omegaOnUnreducedCech51
      (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) Q l) (g.e v)
        (Loc.layer l.t (Stable R M) n x) =
      Omega.unwrap (g.e v) (Parameter.slot (k:=k) n (P.chart.q (β x))) := by
  let read : P.R → k := fun d =>
    Omega.unwrap (g.e v) (Parameter.slot (k:=k) n d)
  let lhs : k := ((omegaOnUnreducedCech51
    (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) Q l) (g.e v))
    (Loc.layer l.t (Stable R M) n x)
  have h₀ : lhs = read (Q.q x) :=
    representedUnreducedCechFraction51 W P Q l g v n x
  have h₁ : read (Q.q x) = read (P.chart.q (β x)) := congrArg read (mark x).symm
  exact Eq.trans h₀ h₁

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 6500 in
include mark g red in
/-- All compatibility is proved here for the same coefficient read by the
verified unreduced fraction theorem. The geometric specialization provides the
three independent support, finite-length and end-ring terms below. -/
def originalCoefficientAtCechOfMarked51
    (support : (centrePrincipal51 R (Stable R M) l.t).radical = centreJac51 R (Stable R M))
    (finite : Module.Finite k W.words.fragment.H0 → Subsingleton D ∧ Subsingleton (Omega k P.R))
    (endom : bimoduleEnd P.chart.actions ≃ₐ[k] Subalgebra.center k D) :
    OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=Stable R M) (Λ:=Λ) W P β l.t D := by
  let j : Omega k P.R ≃ₗ[k] originalCechOmega51 k R (Stable R M) l.t :=
    omegaOnUnreducedCech51 AlgEquiv.refl Q l
  let L (a : W.words.fragment.H0) : Module.End k (originalCechOmega51 k R (Stable R M) l.t) :=
    cechDualAct51 k R (Stable R M) l.t (LinearMap.mulRight R (β.symm a))
  let T (a : W.words.fragment.H0) : Module.End k (originalCechOmega51 k R (Stable R M) l.t) :=
    cechDualAct51 k R (Stable R M) l.t (LinearMap.mulLeft R (β.symm a))
  have h := originalIntrinsicCoefficientSides51 P.chart Q β l mark
  have hl (a : W.words.fragment.H0) (w : Omega k P.R) :
      j (P.chart.actions.left a w) = L a (j w) := h.1 a w
  have hr (a : W.words.fragment.H0) (w : Omega k P.R) :
      j (P.chart.actions.right w a) = T a (j w) := h.2 a w
  refine {
    support := support
    geometric := g
    coefficient := j
    fraction := fun z n x =>
      originalFractionAtMarkedLayer51 W P Q β l mark g (fullHminus W z) n x
    left := fun a x => (congrArg j (g.left a x)).trans (hl a (g.e x))
    right := fun x a => (congrArg j (g.right x a)).trans (hr a (g.e x))
    reduced := red
    finite_case := ?_
    endRing := (endOnIntrinsic51 P.chart j L T hl hr).trans endom
    normalization := originalIntrinsicNormalization51 W P g j red L T hl hr }
  · intro hf
    obtain ⟨hc,ho⟩ := finite hf
    exact ⟨hc,⟨fun x y => g.e.injective (@Subsingleton.elim _ ho _ _)⟩,
      ⟨fun x y => j.symm.injective (@Subsingleton.elim _ ho _ _)⟩⟩

#print axioms originalCoefficientAtCechOfMarked51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
