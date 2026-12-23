import HigherReconstruction.PaperJoins.Sec051GenericCechRecordOnOtherNumerator

set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport
attribute [local instance] cechKModule51
universe u
variable {k R B C Λ D : Type u} [Field k] [CommRing R] [Algebra k R]
    [Ring B] [Algebra R B] [Algebra k B] [Ring C] [Algebra R C] [Algebra k C]
    [Ring Λ] [Algebra k Λ] [Ring D] [Algebra k D]

private def consumeRebased51 {Out : Type u} (W : HAdjoin.Data k Λ)
    (P : Pack k W.words.fragment.H0)
    (β : B ≃ₐ[k] W.words.fragment.H0) (δ : C ≃ₐ[k] W.words.fragment.H0) (t : R)
    (emit : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=C) W P δ t D → Out)
    (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) W P β t D)
    (J : originalCechOmega51 k R B t ≃ₗ[k] originalCechOmega51 k R C t)
    (sup : (centrePrincipal51 R C t).radical = centreJac51 R C)
    (fr : ∀ (z : LinearMap.ker (balanced W).bd) (n : ℕ) (y : C),
      J (s.coefficient (s.geometric.e (fullHminus W z))) (Loc.layer t C n y) =
      Omega.unwrap (s.geometric.e (fullHminus W z)) (Parameter.slot (k:=k) n (P.chart.q (δ y))))
    (two : ∀ (a b : W.words.fragment.H0) (v : originalCechOmega51 k R B t),
      J (cechDualAct51 k R B t ((LinearMap.mulLeft R (β.symm b)).comp
        (LinearMap.mulRight R (β.symm a))) v) =
      cechDualAct51 k R C t ((LinearMap.mulLeft R (δ.symm b)).comp
        (LinearMap.mulRight R (δ.symm a))) (J v)) : Out :=
  emit (rebaseActualCechRecord51 W P β δ t s J (cechRecordSidesOfSandwich51 t β δ J two) sup fr)

private def asLiteralIdentityRecord51 (W : HAdjoin.Data k Λ) [ρ : Algebra R W.words.fragment.H0]
    (P : Pack k W.words.fragment.H0) (t : R) :
    OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=W.words.fragment.H0) W P
      (AlgEquiv.refl : W.words.fragment.H0 ≃ₐ[k] W.words.fragment.H0) t D →
      literalIdentityCechTarget51 (k:=k) (R:=R) W (ρ:=ρ) P t D :=
  id

/-- The unaltered public API, inferred by partial application rather than
forcing the large remainder of the telescope against its own unfolding. -/
def literalIdentityCechTransport51 (W : HAdjoin.Data k Λ) [ρ : Algebra R W.words.fragment.H0]
    (P : Pack k W.words.fragment.H0) (β : B ≃ₐ[k] W.words.fragment.H0) (t : R) :=
  consumeRebased51 (k:=k) (R:=R) (B:=B) (C:=W.words.fragment.H0) (D:=D)
    (Out:=literalIdentityCechTarget51 (k:=k) (R:=R) W (ρ:=ρ) P t D)
    W P β (AlgEquiv.refl : W.words.fragment.H0 ≃ₐ[k] W.words.fragment.H0) t
    (asLiteralIdentityRecord51 (D:=D) W (ρ:=ρ) P t)

#print axioms literalIdentityCechTransport51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
