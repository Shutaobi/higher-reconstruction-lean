import HigherReconstruction.PaperJoins.Sec051OriginalCenterToBaseCechSameLayersAndAction
import HigherReconstruction.PaperJoins.Sec051OriginalJacPowerTorsionAndActualInjectiveLifts

/- Uncompiled. Combine the already accepted concrete torsion-complex equivalence
and identical-fraction base comparison on abstract R,Z,B, so all HPow and
SMul elaboration stays generic. No chosen presentation or new support object. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {k R Z B E F G : Type u} [Field k] [CommRing R] [CommRing Z]
    [Algebra k R] [Algebra R Z]
    [AddCommGroup B] [Module R B] [Module Z B] [IsScalarTower R Z B]
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (t : R) (j : B →ₗ[Z] E) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G)
    (hj : Function.Injective j) (h0 : LinearMap.ker f=LinearMap.range j)
    (h1 : LinearMap.ker g=LinearMap.range f)
    [noethZ : IsNoetherianRing Z] [injE : Module.Injective Z E]

/-- The original scalar action on the literal Γ quotient. -/
def actualGammaCoeffKModule51 : Module k (H1 (algebraMap R Z t) f g h1) :=
  Module.compHom (H1 (algebraMap R Z t) f g h1) ((algebraMap R Z).comp (algebraMap k R))
/-- The same k-action already used on a base-ring Čech coefficient. -/
def actualCechCoeffKModule51 : Module k (Loc.H t B) :=
  Module.compHom (Loc.H t B) (algebraMap k R)
attribute [local instance] actualGammaCoeffKModule51 actualCechCoeffKModule51

/-- Linear comparison with the original scalar restriction, no geometric
assumptions. The action below is induced on the actual chain quotient. -/
def actualGammaToBaseCechLinear51 :
    H1 (algebraMap R Z t) f g h1 ≃ₗ[k] Loc.H t B :=
  let q := injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1
  let c := actualCechAlongOriginalScalars51 (Z:=Z) (B:=B) t
  let e := q.toAddEquiv.trans c
  { toFun := e, invFun := e.symm, left_inv := e.left_inv, right_inv := e.right_inv,
    map_add' := e.map_add,
    map_smul' := fun a z => by
      change c (q ((algebraMap R Z (algebraMap k R a)) • z)) =
        (algebraMap k R a) • c (q z)
      rw [map_smul,actualCechAlongOriginalScalars_smul51] }

theorem actualGammaToBaseCechRead51 (d : Z1 (algebraMap R Z t) g)
    (n : ℕ) (e : E) (b : B) (he : f e=d.val.val)
    (hb : j b=(algebraMap R Z t)^n • e) :
    actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 (Submodule.Quotient.mk d) =
      Loc.layer t B n b := by
  change actualCechAlongOriginalScalars51 (Z:=Z) t
    (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1 (Submodule.Quotient.mk d)) = _
  rw [actualGammaEquivOnClass51,boundary_read51 (algebraMap R Z t) j f g hj h0 h1 d n e b he hb,
    actualCechAlongOriginalScalars_layer51]

theorem actualGammaToBaseCechNatural51 (v : B →ₗ[Z] B) (u0 : E →ₗ[Z] E) (u1 : F →ₗ[Z] F)
    (huj : ∀ b, u0 (j b)=j (v b)) (huf : ∀ e, u1 (f e)=f (u0 e))
    (z : H1 (algebraMap R Z t) f g h1) :
    actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1
      (actualGammaH1Map51 (algebraMap R Z t) f g h1 u0 u1 huf z) =
    Loc.onH t B (v.restrictScalars R) (actualGammaToBaseCechLinear51 (k:=k) t j f g hj h0 h1 z) := by
  change actualCechAlongOriginalScalars51 (Z:=Z) t
     (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1
       (actualGammaH1Map51 (algebraMap R Z t) f g h1 u0 u1 huf z)) =
    Loc.onH t B (v.restrictScalars R)
      (actualCechAlongOriginalScalars51 (Z:=Z) t
        (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1 z))
  rw [actualGammaH1Naturality51 (algebraMap R Z t) j f g hj h0 h1 v u0 u1 huj huf,
    actualCechAlongOriginalScalars_natural51]

section Independent
include hj h0 noethZ injE
omit [Module R B] [IsScalarTower R Z B]
/-- Actual quotient map transported under genuine central maps, with the lift-independent map on H1 (for any genuine lifts). -/
theorem actualGammaToBaseCechNaturalIndependent51
    (v : B →ₗ[Z] B) (u0 u0' : E →ₗ[Z] E) (u1 u1' : F →ₗ[Z] F)
    (hj0 : ∀ b, u0 (j b)=j (v b)) (hf0 : ∀ e, u1 (f e)=f (u0 e))
    (hj1 : ∀ b, u0' (j b)=j (v b)) (hf1 : ∀ e, u1' (f e)=f (u0' e)) :
    actualGammaH1Map51 (algebraMap R Z t) f g h1 u0 u1 hf0 =
      actualGammaH1Map51 (algebraMap R Z t) f g h1 u0' u1' hf1 := by
  apply LinearMap.ext
  intro z
  apply (injectiveTorsionCohomologyEquiv51 (algebraMap R Z t) j f g hj h0 h1).injective
  rw [actualGammaH1Naturality51 (algebraMap R Z t) j f g hj h0 h1 v u0 u1 hj0 hf0,
    actualGammaH1Naturality51 (algebraMap R Z t) j f g hj h0 h1 v u0' u1' hj1 hf1]

end Independent

#print axioms actualGammaToBaseCechLinear51
#print axioms actualGammaToBaseCechRead51
#print axioms actualGammaToBaseCechNatural51
#print axioms actualGammaToBaseCechNaturalIndependent51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
end
