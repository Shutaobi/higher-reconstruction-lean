import HigherReconstruction.DiagonalBRTVStableCrossHomComposition31
import HigherReconstruction.DiagonalSelectedTwAllCM

/-! The genuine degree-zero stable category on the very same finite MCM
(or zero) modules used by the geometric Takahashi consumer. Its Hom are
the original Through quotients and its composition is ordinary linear
composition modulo the finite free ideal. No shifts or Dist are yet added. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
open CategoryTheory
open HigherReconstruction.D5Contact.Formal.Geometry.Fibre.Through

variable (R : Type) [CommRing R] [IsLocalRing R] (d : ℕ)

private def actualOrdinaryStableCMCategoryStruct31 : CategoryStruct.{0} (Objects R d) where
  Hom U V := StableHom R U.val.M V.val.M
  id U := (nulls R U.val.M U.val.M).mkQ LinearMap.id
  comp f g := stableCompAfter31 f g

def actualOrdinaryStableCMCategory31 : Category.{0} (Objects R d) where
  toCategoryStruct := actualOrdinaryStableCMCategoryStruct31 R d
  id_comp := by
    intro U V f
    exact stableCompAfter_id_comp31 f
  comp_id := by
    intro U V f
    exact stableCompAfter_comp_id31 f
  assoc := by
    intro U V W Z f g h
    exact stableCompAfter_assoc31 f g h

/-- Class of an actual ordinary map on the unchanged MCM modules. -/
def actualOrdinaryStableCMClass31 {U V : Objects R d} (f : U.val.M →ₗ[R] V.val.M) :
    letI := actualOrdinaryStableCMCategory31 R d; U ⟶ V :=
  (nulls R U.val.M V.val.M).mkQ f

theorem actualOrdinaryStableCMClass_comp31 {U V W : Objects R d}
    (f : U.val.M →ₗ[R] V.val.M) (g : V.val.M →ₗ[R] W.val.M) :
    letI := actualOrdinaryStableCMCategory31 R d
    actualOrdinaryStableCMClass31 R d f ≫ actualOrdinaryStableCMClass31 R d g =
      actualOrdinaryStableCMClass31 R d (g.comp f) :=
  stableCompAfter_mkQ31 f g

#print axioms actualOrdinaryStableCMCategory31
#print axioms actualOrdinaryStableCMClass31
#print axioms actualOrdinaryStableCMClass_comp31
end HigherReconstruction.PeifferBar.Adjoined.Modifying.AllCM
end
