import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.Functors

/-! The ring-sheaf arrow needed by the native module adjunction is the
literal structure-sheaf morphism of the given scheme arrow, with only
the value category changed from commutative rings to rings. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

def nativeActualModulePullbackRingArrow (g : Y ⟶ X) :
    X.ringCatSheaf ⟶ (TopCat.Sheaf.pushforward RingCat.{u} g.base).obj Y.ringCatSheaf :=
  ⟨Functor.whiskerRight g.c (forget₂ CommRingCat.{u} RingCat.{u})⟩

theorem nativeActualModulePullbackRingArrow_app (g : Y ⟶ X) (W : X.Opens) :
    ((nativeActualModulePullbackRingArrow g).val.app (op W)).hom = (g.app W).hom := rfl

#print axioms nativeActualModulePullbackRingArrow
#print axioms nativeActualModulePullbackRingArrow_app
end HigherReconstruction.D5ActualAffine
end
