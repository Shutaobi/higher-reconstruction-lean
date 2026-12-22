import D5ActualModuleSelfExtension
import Mathlib.CategoryTheory.Functor.FullyFaithful

/-! The exact two inverse arrows of an ordinary self-extension
under a full ordinary module functor and a named middle-object
iso. The endpoints are literally the specified original U. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
open AlgebraicGeometry CategoryTheory
universe u
variable {X Y : Scheme.{u}}
variable (F : Y.Modules ⥤ X.Modules) [F.Full] {U M : Y.Modules}
variable (S : NativeActualModuleSelfExtension (F.obj U)) (w : F.obj M ≅ S.middle)

def inverseInclusion : U ⟶ M := F.preimage (S.inclusion ≫ w.inv)

def inverseQuotient : M ⟶ U := F.preimage (w.hom ≫ S.quotient)

theorem inverseInclusion_map : F.map (S.inverseInclusion F w) = S.inclusion ≫ w.inv :=
  F.map_preimage _

theorem inverseQuotient_map : F.map (S.inverseQuotient F w) = w.hom ≫ S.quotient :=
  F.map_preimage _

#print axioms inverseInclusion_map
#print axioms inverseQuotient_map
end HigherReconstruction.D5ActualAffine.NativeActualModuleSelfExtension
end
