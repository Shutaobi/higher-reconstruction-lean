import HigherReconstruction.PaperJoins.Sec051ActualResolutionH1ToBaseCechWithOriginalAction

/- The map on the actual H¹ quotient is induced by actual two-term
injective lifts for arbitrary v. The caller supplies neither lift, and
both genuine injectivity hypotheses remain explicit. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {Z B E F G : Type u} [CommRing Z]
    [AddCommGroup B] [Module Z B] [AddCommGroup E] [Module Z E]
    [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (t : Z) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective Z E] [Module.Injective Z F]

def actualGammaEndFromInjectives51 (v : B →ₗ[Z] B) : H1 t f g h1 →ₗ[Z] H1 t f g h1 :=
  let h := actualFirstTwoInjectiveLifts51 j f hj h0 v
  actualGammaH1Map51 t f g h1 (Classical.choose h)
    (Classical.choose (Classical.choose_spec h))
    (Classical.choose_spec (Classical.choose_spec h)).2

/-- It is the literal chain-induced map for a pair of real lifts, not merely
an endomorphism of Čech transported by the comparison. -/
theorem actualGammaEndFromInjectives_hasLifts51 (v : B →ₗ[Z] B) :
    ∃ (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F),
      (∀ b, u0 (j b) = j (v b)) ∧
      ∃ huf : ∀ e, u1 (f e) = f (u0 e),
        actualGammaEndFromInjectives51 t j f g hj h0 h1 v =
          actualGammaH1Map51 t f g h1 u0 u1 huf := by
  let h := actualFirstTwoInjectiveLifts51 j f hj h0 v
  exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec h),
    (Classical.choose_spec (Classical.choose_spec h)).1,
    (Classical.choose_spec (Classical.choose_spec h)).2, rfl⟩

variable [IsNoetherianRing Z]
theorem actualGammaEndFromInjectives_natural51 (v : B →ₗ[Z] B) (z : H1 t f g h1) :
    injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1
      (actualGammaEndFromInjectives51 t j f g hj h0 h1 v z) =
    Loc.onH t B v (injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1 z) := by
  obtain ⟨u0,u1,huj,huf,hmap⟩ := actualGammaEndFromInjectives_hasLifts51 t j f g hj h0 h1 v
  rw [hmap]
  exact actualGammaH1Naturality51 t j f g hj h0 h1 v u0 u1 huj huf z

/-- The chosen map is independent of the choices of real chain lifts. -/
theorem actualGammaEndFromInjectives_eqAny51 (v : B →ₗ[Z] B)
    (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huj : ∀ b, u0 (j b)=j (v b)) (huf : ∀ e, u1 (f e)=f (u0 e)) :
    actualGammaEndFromInjectives51 t j f g hj h0 h1 v =
      actualGammaH1Map51 t f g h1 u0 u1 huf := by
  apply LinearMap.ext
  intro z
  apply (injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1).injective
  rw [actualGammaEndFromInjectives_natural51,
    actualGammaH1Naturality51 t j f g hj h0 h1 v u0 u1 huj huf]

section Base
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] [Algebra R Z]
    [Module R B] [IsScalarTower R Z B] (s : R)
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

theorem actualGammaEndFromInjectives_baseNaturality51 (v : B →ₗ[Z] B)
    (z : H1 (algebraMap R Z s) f g h1) :
    actualGammaToBaseCechLinear51 (k:=k) s j f g hj h0 h1
      (actualGammaEndFromInjectives51 (algebraMap R Z s) j f g hj h0 h1 v z) =
    Loc.onH s B (v.restrictScalars R)
      (actualGammaToBaseCechLinear51 (k:=k) s j f g hj h0 h1 z) := by
  obtain ⟨u0,u1,huj,huf,hmap⟩ := actualGammaEndFromInjectives_hasLifts51
    (algebraMap R Z s) j f g hj h0 h1 v
  rw [hmap]
  exact actualGammaToBaseCechNatural51 (k:=k) s j f g hj h0 h1 v u0 u1 huj huf z
end Base

#print axioms actualGammaEndFromInjectives_hasLifts51
#print axioms actualGammaEndFromInjectives_eqAny51
#print axioms actualGammaEndFromInjectives_baseNaturality51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
