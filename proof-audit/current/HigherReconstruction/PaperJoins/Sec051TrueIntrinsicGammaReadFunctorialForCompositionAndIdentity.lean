import HigherReconstruction.PaperJoins.Sec051ActualGammaEndFromBothInjectives
import HigherReconstruction.PaperJoins.Sec051OriginalCentreScalarSupportAndSandwich

/- Functoriality on actual H¹ endomorphisms, using the existing true
lift-induced map and its known natural read on all unreduced fractions.
This is independent of any particular geometric odd coefficient. -/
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
    [Module.Injective Z E] [Module.Injective Z F] [noethZ : IsNoetherianRing Z]

omit noethZ in
private theorem actualCechOnHCompose51 (a b : Module.End Z B) (z : Loc.H t B) :
    Loc.onH t B (a.comp b) z = Loc.onH t B a (Loc.onH t B b z) := by
  obtain ⟨n,x,rfl⟩ := Loc.rep t B z
  simp only [Loc.onH_layer,LinearMap.comp_apply]

include noethZ in
theorem actualGammaEndFromInjectives_comp51 (a b : Module.End Z B) :
    actualGammaEndFromInjectives51 t j f g hj h0 h1 (a.comp b) =
      (actualGammaEndFromInjectives51 t j f g hj h0 h1 a).comp
        (actualGammaEndFromInjectives51 t j f g hj h0 h1 b) := by
  apply LinearMap.ext
  intro z
  let rd := injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1
  let ma := actualGammaEndFromInjectives51 t j f g hj h0 h1 a
  let mb := actualGammaEndFromInjectives51 t j f g hj h0 h1 b
  apply rd.injective
  change rd (actualGammaEndFromInjectives51 t j f g hj h0 h1 (a.comp b) z) =
    rd (ma (mb z))
  calc
    _ = Loc.onH t B (a.comp b) (rd z) :=
      actualGammaEndFromInjectives_natural51 t j f g hj h0 h1 (a.comp b) z
    _ = Loc.onH t B a (Loc.onH t B b (rd z)) := actualCechOnHCompose51 t a b (rd z)
    _ = Loc.onH t B a (rd (mb z)) :=
      congrArg (Loc.onH t B a) (actualGammaEndFromInjectives_natural51 t j f g hj h0 h1 b z).symm
    _ = _ := (actualGammaEndFromInjectives_natural51 t j f g hj h0 h1 a (mb z)).symm

include noethZ in
theorem actualGammaEndFromInjectives_id51 :
    actualGammaEndFromInjectives51 t j f g hj h0 h1 (LinearMap.id : Module.End Z B) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  let rd := injectiveTorsionCohomologyEquiv51 t j f g hj h0 h1
  apply rd.injective
  change rd (actualGammaEndFromInjectives51 t j f g hj h0 h1 (LinearMap.id : Module.End Z B) z) = rd z
  calc
    _ = Loc.onH t B (LinearMap.id : Module.End Z B) (rd z) :=
      actualGammaEndFromInjectives_natural51 t j f g hj h0 h1 LinearMap.id z
    _ = _ := by
      obtain ⟨n,x,hx⟩ := Loc.rep t B (rd z)
      rw [← hx,Loc.onH_layer,LinearMap.id_apply]

#print axioms actualGammaEndFromInjectives_comp51
#print axioms actualGammaEndFromInjectives_id51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
universe u
variable (R A : Type u) [CommRing R] [Ring A] [Algebra R A]
attribute [local instance] originalCentreAlgebra51

theorem originalCentralSandwichComposition51 (a b : A) :
    originalCentralSandwichLinear51 R A a b =
      (originalCentralSandwichLinear51 R A a 1).comp
        (originalCentralSandwichLinear51 R A 1 b) := by
  apply LinearMap.ext
  intro x
  change b*(x*a) = (1:A)*((b*(x*1))*a)
  simp only [mul_one,one_mul,mul_assoc]

#print axioms originalCentralSandwichComposition51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
