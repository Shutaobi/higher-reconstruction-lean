import HigherReconstruction.DiagonalBRTVNativeTestConeRightRaw31

/-! Associativity and vanishing of the original right action on the
actual two cone components, with the actual signed degree shift. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V W : S} (c : L.Test X Y Z)

theorem actualNativeTestConeRightRaw_zero31 {p q n : ℤ} (e : p+q=n)
    (x : (mappingCone (Table.post V c.f)).X p) :
    actualNativeTestConeRightRaw31 (U:=U) c e x (0 : (L.hom U V).X q) = 0 := by
  change (L.m e x.1 0,L.m (show p+1+q=n+1 by omega) x.2 0) = (0,0)
  rw [map_zero,map_zero]

theorem actualNativeTestConeRightRaw_assoc31 {p q r i j n : ℤ}
    (e₁ : p+q=i) (e₂ : i+r=n) (e₃ : q+r=j) (e₄ : p+j=n)
    (x : (mappingCone (Table.post W c.f)).X p)
    (y : (L.hom V W).X q) (z : (L.hom U V).X r) :
    actualNativeTestConeRightRaw31 c e₂ (actualNativeTestConeRightRaw31 c e₁ x y) z =
      actualNativeTestConeRightRaw31 c e₄ x (L.m e₃ y z) := by
  exact Prod.ext (L.reassoc e₁ e₂ e₃ e₄ x.1 y z)
    (L.reassoc (show p+1+q=i+1 by omega) (show i+1+r=n+1 by omega) e₃
      (show p+1+j=n+1 by omega) x.2 y z)

#print axioms actualNativeTestConeRightRaw_zero31
#print axioms actualNativeTestConeRightRaw_assoc31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
