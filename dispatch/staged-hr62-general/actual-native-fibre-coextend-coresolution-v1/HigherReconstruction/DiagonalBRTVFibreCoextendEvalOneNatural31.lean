import HigherReconstruction.DiagonalBRTVFibreCoextendEvalOneKernel31

/-! The original evaluation-at-one counit is natural for the actual
coextension along π, including its restriction to the ambient ring. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}
local notation "S" => P k I

abbrev actualFibreCoextendTerm31 (s : Fibre k R F) (J : ModuleCat.{u} S) :
    ModuleCat.{u} R :=
  (ModuleCat.coextendScalars.{u,u,u} s.π.toRingHom).obj J

def actualFibreCoextendTermMap31 (s : Fibre k R F) {J T : ModuleCat.{u} S}
    (f : J ⟶ T) : actualFibreCoextendTerm31 s J →ₗ[R] actualFibreCoextendTerm31 s T :=
  ((ModuleCat.coextendScalars.{u,u,u} s.π.toRingHom).map f).hom

def actualFibreCoextendRestrictedMap31 (s : Fibre k R F) {J T : ModuleCat.{u} S}
    (f : J ⟶ T) :
    actualFibreCoextendRestricted31 s J →ₗ[S] actualFibreCoextendRestricted31 s T :=
  ((ModuleCat.restrictScalars.{u,u,u} s.π.toRingHom).map
    ((ModuleCat.coextendScalars.{u,u,u} s.π.toRingHom).map f)).hom

theorem actualFibreCoextendRestrictedMap_apply31 (s : Fibre k R F) {J T : ModuleCat.{u} S}
    (f : J ⟶ T) (x : actualFibreCoextendRestricted31 s J) :
    actualFibreCoextendRestrictedMap31 s f x =
      (show actualFibreCoextendRestricted31 s T from
        actualFibreCoextendTermMap31 s f (show actualFibreCoextendTerm31 s J from x)) := rfl

theorem actualFibreCoextendEvalOne_naturality31 (s : Fibre k R F) {J T : ModuleCat.{u} S}
    (f : J ⟶ T) (x : actualFibreCoextendRestricted31 s J) :
    actualFibreCoextendEvalOne31 s T (actualFibreCoextendRestrictedMap31 s f x) =
      f.hom (actualFibreCoextendEvalOne31 s J x) := by
  let adj := ModuleCat.restrictCoextendScalarsAdj.{u,u,u} s.π.toRingHom
  exact congrArg (fun q : actualFibreCoextendRestricted31 s J ⟶ T => q.hom x)
    (adj.counit.naturality f)

theorem actualFibreCoextendRestrictedMap_sq_zero31 (s : Fibre k R F)
    {J T U : ModuleCat.{u} S} (f : J ⟶ T) (g : T ⟶ U)
    (h : ∀ x : J, g.hom (f.hom x) = 0) (x : actualFibreCoextendRestricted31 s J) :
    actualFibreCoextendRestrictedMap31 s g (actualFibreCoextendRestrictedMap31 s f x) = 0 := by
  apply actualFibreCoextendEvalOne_injective31 s U
  calc
    _ = g.hom (actualFibreCoextendEvalOne31 s T (actualFibreCoextendRestrictedMap31 s f x)) :=
      actualFibreCoextendEvalOne_naturality31 s g _
    _ = g.hom (f.hom (actualFibreCoextendEvalOne31 s J x)) :=
      congrArg g.hom (actualFibreCoextendEvalOne_naturality31 s f x)
    _ = 0 := h _
    _ = _ := (map_zero (actualFibreCoextendEvalOne31 s U)).symm

#print axioms actualFibreCoextendRestrictedMap_apply31
#print axioms actualFibreCoextendEvalOne_naturality31
#print axioms actualFibreCoextendRestrictedMap_sq_zero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
