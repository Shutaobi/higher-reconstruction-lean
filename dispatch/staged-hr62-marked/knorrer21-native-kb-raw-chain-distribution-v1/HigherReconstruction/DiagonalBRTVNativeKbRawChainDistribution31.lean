import HigherReconstruction.DiagonalBRTVNativeKbRepresentativeAddition31

/-! Literal composition of the original bounded chain arrows is
distributive over the checked literal sum. No quotient group law is
needed for either identity. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
open CategoryTheory
open DiagonalTower (Chain Cochain)
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R}

private theorem actualNativeAddComp_chainExt31 {X Y : Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

theorem actualNativeBoundedChainAdd_comp31 (f f' : A ⟶ B) (g : B ⟶ C) :
    actualNativeBoundedChainAdd31 f f' ≫ g =
      actualNativeBoundedChainAdd31 (f ≫ g) (f' ≫ g) := by
  apply actualNativeAddComp_chainExt31
  intro i x
  exact map_add (g.app i) (f.app i x) (f'.app i x)

theorem actualNativeBoundedChainComp_add31 (f : A ⟶ B) (g g' : B ⟶ C) :
    f ≫ actualNativeBoundedChainAdd31 g g' =
      actualNativeBoundedChainAdd31 (f ≫ g) (f ≫ g') := by
  apply actualNativeAddComp_chainExt31
  intro i x
  rfl

#print axioms actualNativeBoundedChainAdd_comp31
#print axioms actualNativeBoundedChainComp_add31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh.NativeHomotopy
end
