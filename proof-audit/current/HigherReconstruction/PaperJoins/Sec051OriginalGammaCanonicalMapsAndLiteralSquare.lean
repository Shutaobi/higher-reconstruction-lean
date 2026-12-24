import HigherReconstruction.PaperJoins.Sec051OriginalCechSandwichAtNativeLayers
import HigherReconstruction.PaperJoins.Sec051ActualGammaEndFromBothInjectives

/- The first two injectives are real, and the chosen Γ H¹ map already
has a verified existence/naturality theorem. First restrict its scalars
generically, then check its read square on the ORIGINAL central action. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead
open HigherReconstruction.PeifferBar.Adjoined.Modifying.CechSupport
universe u
variable {k R Z E F G : Type u} [Field k] [CommRing R] [CommRing Z] [Algebra k R] [Algebra R Z]
    [AddCommGroup E] [Module Z E] [AddCommGroup F] [Module Z F] [AddCommGroup G] [Module Z G]
    (t : R) (f : E →ₗ[Z] F) (g : F →ₗ[Z] G) (h1 : LinearMap.ker g = LinearMap.range f)
attribute [local instance] actualGammaCoeffKModule51

def actualGammaEndRestrictK51
    (u : Module.End Z (H1 (algebraMap R Z t) f g h1)) :
    Module.End k (H1 (algebraMap R Z t) f g h1) where
  toFun := u
  map_add' := u.map_add
  map_smul' c x := u.map_smul (algebraMap R Z (algebraMap k R c)) x


section ReadSquare
variable {B : Type u} [AddCommGroup B] [Module R B] [Module Z B] [IsScalarTower R Z B]
    (j : B →ₗ[Z] E) (hj : Function.Injective j) (h0 : LinearMap.ker f = LinearMap.range j)
    [Module.Injective Z E] [Module.Injective Z F]
attribute [local instance] actualCechCoeffKModule51

/-- The literal read is supplied explicitly. Its already proved action
component is applied to the actual lifts of the canonical chain map. -/
theorem canonicalGammaSquareOfLiteralReadLaw51
    (rd : H1 (algebraMap R Z t) f g h1 ≃ₗ[k] Loc.H t B)
    (hr : ActualGammaReadLaws51 t j f g h1 rd)
    (v : Module.End Z B) (w : Module.End R B) (hv : v.restrictScalars R = w) :
    SandwichReadSquare51 rd
      (actualGammaEndRestrictK51 (k:=k) t f g h1
        (actualGammaEndFromInjectives51 (algebraMap R Z t) j f g hj h0 h1 v))
      (Loc.onH t B w) := by
  intro z
  obtain ⟨u0,u1,huj,huf,hmap⟩ := actualGammaEndFromInjectives_hasLifts51
    (algebraMap R Z t) j f g hj h0 h1 v
  change rd (actualGammaEndFromInjectives51 (algebraMap R Z t) j f g hj h0 h1 v z) =
    Loc.onH t B w (rd z)
  calc
    _ = rd (actualGammaH1Map51 (algebraMap R Z t) f g h1 u0 u1 huf z) :=
      congrArg (fun m : Module.End Z (H1 (algebraMap R Z t) f g h1) => rd (m z)) hmap
    _ = Loc.onH t B (v.restrictScalars R) (rd z) := hr.2 v u0 u1 huj huf z
    _ = _ := congrArg (fun m : Module.End R B => Loc.onH t B m (rd z)) hv

#print axioms canonicalGammaSquareOfLiteralReadLaw51
end ReadSquare

end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM.PrincipalExt.InjectiveRead

namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
open HHPrimitive COS Periodic FiniteQuotient FiniteQuotient.Standard
open D5Contact.Formal.Geometry IsLocalRing ResidueDual ResidueDual.Series
open HHBarMap HHBarMap.DGSide PeriodFold PeifferLinear PeifferBridge TwoTerm
open CechSupport PrincipalExt PrincipalExt.InjectiveRead
universe u
variable {k R M : Type u} [Field k] [CommRing R] [Algebra k R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module k M] [IsScalarTower k R M]
variable {t : R}
attribute [local instance] originalCentreAlgebra51 originalCentreScalarTower51
attribute [local instance] cechKModule51 actualGammaCoeffKModule51

variable {E F G : Type u}
    [AddCommGroup E] [Module (Subalgebra.center R ((Standard.C R M).A k)) E] [AddCommGroup F] [Module (Subalgebra.center R ((Standard.C R M).A k)) F]
    [AddCommGroup G] [Module (Subalgebra.center R ((Standard.C R M).A k)) G]
    (j : ((Standard.C R M).A k) →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] E) (f : E →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] F) (g : F →ₗ[(Subalgebra.center R ((Standard.C R M).A k))] G)
    (hj : Function.Injective j)
    (h0 : LinearMap.ker f = LinearMap.range j)
    (h1 : LinearMap.ker g = LinearMap.range f)
    [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) E] [Module.Injective (Subalgebra.center R ((Standard.C R M).A k)) F]


set_option maxRecDepth 6500 in
set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 140000 in
set_option profiler true in
def intrinsicGammaSandwich51 (a b : ((Standard.C R M).A k)) : Module.End k (H1 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) f g h1) :=
  actualGammaEndRestrictK51 (k:=k) t f g h1
    (actualGammaEndFromInjectives51 (algebraMap R (Subalgebra.center R ((Standard.C R M).A k)) t) j f g hj h0 h1
      (originalCentralSandwichLinear51 R ((Standard.C R M).A k) a b))

#print axioms intrinsicGammaSandwich51
end HigherReconstruction.PeifferBar.Adjoined.Modifying.CentreAtMCM
end
