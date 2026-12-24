import HigherReconstruction.PaperJoins.Sec051OriginalOddModuleToFullIntrinsicGammaDualOnLiteralH0
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u

-- Pure type-level fact: the third old component is not used; the
-- verified full-odd equivalence transports the second component.
theorem subsingletonThroughEquiv51 {X V : Type*}
    (e : X ≃ V) (h : Subsingleton X) : Subsingleton V :=
  ⟨fun v w => e.symm.injective (@Subsingleton.elim X h (e.symm v) (e.symm w))⟩

theorem finiteTripleThroughSourceEquiv51 {D X W V : Type*}
    (e : X ≃ V) (h : Subsingleton D ∧ Subsingleton X ∧ Subsingleton W) :
    Subsingleton D ∧ Subsingleton X ∧ Subsingleton V :=
  ⟨h.1, h.2.1, subsingletonThroughEquiv51 e h.2.1⟩


section GenericFiniteFromOriginalOdd
attribute [local instance] cechKModule51
variable {k R B Λ D V : Type u}
variable [Field k] [CommRing R] [Algebra k R]
variable [Ring B] [Algebra R B] [Algebra k B] [Ring Λ] [Algebra k Λ]
variable [Ring D] [Algebra k D]
variable (W : HAdjoin.Data k Λ) (P : Pack k W.words.fragment.H0)
variable (β : B ≃ₐ[k] W.words.fragment.H0) (t : R)
variable (s : OriginalCoefficientAtCech51 (k:=k) (R:=R) (B:=B) (Λ:=Λ) W P β t D)

-- The existing record projection is now performed at abstract W/P,
-- not at the expansive actual Standard.C original MCM type.
include s in
theorem actualCoefficientFiniteThroughOdd51
    (e : COS.H (full W) (-1) ≃ V)
    (hf : Module.Finite k W.words.fragment.H0) :
    Subsingleton D ∧ Subsingleton (COS.H (full W) (-1)) ∧ Subsingleton V :=
  finiteTripleThroughSourceEquiv51 e (s.finite_case hf)
end GenericFiniteFromOriginalOdd

-- Same approved budget, before *any* actual dependent binder.
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
variable {k R M : Type u}
variable [ik : Field k] [iR : CommRing R] [ikR : Algebra k R]
variable [IsLocalRing R] [iNoeth : IsNoetherianRing R]
variable [iM : AddCommGroup M] [iRM : Module R M] [iFin : Module.Finite R M]
variable [ikM : Module k M] [itower : IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
variable [iE : AddCommGroup E] [iZE : Module (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [iF : AddCommGroup F] [iZF : Module (Subalgebra.center R ((Standard.C R M).A k)) F]
variable [iG : AddCommGroup G] [iZG : Module (Subalgebra.center R ((Standard.C R M).A k)) G]
variable (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E)
variable (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F)
variable (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
variable (hj : Function.Injective j)
variable (h0 : LinearMap.ker f = LinearMap.range j)
variable (h1 : LinearMap.ker g = LinearMap.range f)
variable [injE : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E]
variable [injF : Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]


variable {P : Pack k ((Standard.C R M).A k)}
variable (s : OriginalMCMCoefficientStatement51 k R M P t)


-- Same conclusion, inferred through a small purely type-level lemma,
-- rather than elaborating the original large triple annotation again.
def originalIntrinsicGammaFiniteFromOdd51
    (hf : Module.Finite k ((Standard.C R M).A k)) :=
  let ev := originalOddIntoActualGammaDual51 s j f g hj h0 h1
  @actualCoefficientFiniteThroughOdd51 k R (Stable R M) (Module.End R (R × M))
    (Clean R ((Standard.C R M).A k)) _
    ik iR ikR inferInstance inferInstance inferInstance inferInstance inferInstance
    inferInstance inferInstance
    ((Standard.C R M).data k) P (Standard.actual (T:=R) (M:=M) k) t s ev.toEquiv hf

#print axioms subsingletonThroughEquiv51
#print axioms finiteTripleThroughSourceEquiv51
#print axioms actualCoefficientFiniteThroughOdd51
#print axioms originalIntrinsicGammaFiniteFromOdd51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
