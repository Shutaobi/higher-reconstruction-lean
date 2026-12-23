import HigherReconstruction.PaperJoins.Sec051OriginalMCMBothActions
import HigherReconstruction.PaperJoins.Sec051OriginalUnreducedCechToAlgebraicOmega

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
section WordMark
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0) (g : Represents W P)

/-- The two products are actual cohomology products. Only elements of P.R
are rewritten; no proof search descends into the coefficient equivalence. -/
theorem representedUnreducedCechMarkedOdd51 (a b : W.words.fragment.H0) (sa sb : P.R)
    (ha : P.chart.q a = sa) (hb : P.chart.q b = sb) (z : COS.H (full W) (-1)) :
    g.e (multiply (multiply ((fullH0 W).symm a) z rfl) ((fullH0 W).symm b) rfl) =
      Omega.right sb (Omega.left sa (g.e z)) := by
  calc
    _ = P.chart.actions.right (g.e (multiply ((fullH0 W).symm a) z rfl)) b :=
      g.right _ b
    _ = P.chart.actions.right (P.chart.actions.left a (g.e z)) b :=
      congrArg (fun v : Omega k P.R => P.chart.actions.right v b) (g.left a z)
    _ = Omega.right (P.chart.q b) (Omega.left sa (g.e z)) :=
      congrArg (fun x : P.R => Omega.right (P.chart.q b) (Omega.left x (g.e z))) ha
    _ = _ := congrArg (fun x : P.R => Omega.right x (Omega.left sa (g.e z))) hb
end WordMark

section CechFromRepresents
variable {k Λ R M : Type u} [Field k] [Ring Λ] [Algebra k Λ]
    [CommRing R] [Algebra k R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
    (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
    (Q : Parameter k (Stable R M) P.R)
    (l : Lift (AlgEquiv.refl : Stable R M ≃ₐ[k] Stable R M) Q)
    (β : Stable R M → W.words.fragment.H0)
    (mark : ∀ d, P.chart.q (β d) = Q.q d) (g : Represents W P)

set_option maxRecDepth 6500 in
/-- The coefficient is one fixed composite; only its ordinary slot is evaluated below. -/
def representedUnreducedCechEquiv51 :
    letI := Module.compHom (Loc.H l.t (Stable R M)) (algebraMap k R)
    COS.H (full W) (-1) ≃ₗ[k] (Loc.H l.t (Stable R M) →ₗ[k] k) :=
  g.e.trans (omegaOnUnreducedCech51 AlgEquiv.refl Q l)

theorem representedUnreducedCechFraction51 (z : COS.H (full W) (-1)) (n : ℕ) (x : Stable R M) :
    representedUnreducedCechEquiv51 W P Q l g z (Loc.layer l.t (Stable R M) n x) =
      Omega.unwrap (g.e z) (Parameter.slot (k:=k) n (Q.q x)) :=
  omegaOnUnreducedCech_fraction51 AlgEquiv.refl Q l (g.e z) n x

include mark in
theorem representedUnreducedCechBoth51 (a b : Stable R M) (z : COS.H (full W) (-1))
    (y : Loc.H l.t (Stable R M)) :
    representedUnreducedCechEquiv51 W P Q l g
      (multiply (multiply ((fullH0 W).symm (β a)) z rfl) ((fullH0 W).symm (β b)) rfl) y =
    representedUnreducedCechEquiv51 W P Q l g z
      (Loc.onH l.t (Stable R M) ((LinearMap.mulLeft R b).comp (LinearMap.mulRight R a)) y) :=
  (congrArg (fun w : Omega k P.R => omegaOnUnreducedCech51 AlgEquiv.refl Q l w y)
    (representedUnreducedCechMarkedOdd51 W P g (β a) (β b) (Q.q a) (Q.q b) (mark a) (mark b) z)).trans
    (omegaOnUnreducedCech_both51 AlgEquiv.refl Q l a b (g.e z) y)

#print axioms representedUnreducedCechFraction51
#print axioms representedUnreducedCechMarkedOdd51
#print axioms representedUnreducedCechBoth51
end CechFromRepresents
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
