import HigherReconstruction.DiagonalBRTVQuotient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Coextension along the original fibre map preserves a given ambient
injective. This is only a termwise assertion, not an injective resolution. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
open CategoryTheory FormalDiagonalHessian
universe u
variable {k I R : Type u} [Field k] [CommRing R] [Algebra k R]
variable {F : P k I}

theorem actualFibreCoextendScalars_injective31 (s : Fibre k R F)
    (J : ModuleCat.{u} (P k I)) (hJ : CategoryTheory.Injective J) :
    CategoryTheory.Injective
      ((ModuleCat.coextendScalars.{u,u,u} s.π.toRingHom).obj J) :=
  (ModuleCat.restrictCoextendScalarsAdj.{u,u,u} s.π.toRingHom).map_injective J hJ

#print axioms actualFibreCoextendScalars_injective31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.Fibre
