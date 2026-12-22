import HigherReconstruction.DiagonalBRTVNativeTestOutgoingEval31
import HigherReconstruction.DiagonalBRTVNativeTestOutgoingCheck31

/-! Actual evaluation respects both the same raw right
precomposition and the true outgoing comparison. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

theorem actualNativeTestOutgoingEval_pre31 {p q a b n t : ℤ}
    (e₁ : q+a=b) (e₂ : p+1+b=t) (e₃ : p+1+q=n) (e₄ : n+a=t)
    (f : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p)
    (y : (mappingCone (Table.post V c.f)).X q) (z : (L.hom U V).X a) :
    actualNativeTestOutgoingEval31 c W e₂ f (actualNativeTestConeRightRaw31 c e₁ y z) =
      L.m e₄ (actualNativeTestOutgoingEval31 c W e₃ f y) z := by
  have s₁ : q+1+a=b+1 := by omega
  have s₂ : p+(b+1)=t := by omega
  have s₃ : p+(q+1)=n := by omega
  change L.m e₂ f.1 (L.m e₁ y.1 z) + L.m s₂ f.2 (L.m s₁ y.2 z) =
    L.m e₄ (L.m e₃ f.1 y.1+L.m s₃ f.2 y.2) z
  rw [← L.reassoc e₃ e₄ e₁ e₂ f.1 y.1 z,← L.reassoc s₃ e₄ s₁ s₂ f.2 y.2 z,
    map_add,LinearMap.add_apply]

theorem actualNativeTestOutgoingEval_check31 {p q n : ℤ} (e : p+1+q=n)
    (z : (L.hom Z W).X (p+1)) (y : (mappingCone (Table.post U c.f)).X q) :
    actualNativeTestOutgoingEval31 c W e ((actualNativeTestOutgoingCheck31 c W).app p z) y =
      L.m e z ((c.check U).app q y) := by
  have a : p+1+(-1)=p := by omega
  have b : p+(q+1)=n := by omega
  have h : -1+(q+1)=q := by omega
  change L.m e (L.m (add_zero (p+1)) z c.i.val) y.1 +
    L.m b (L.m a z c.h) y.2 =
      L.m e z (L.m (zero_add q) c.i.val y.1 + L.m h c.h y.2)
  rw [L.reassoc (add_zero (p+1)) e (zero_add q) e z c.i.val y.1,
    L.reassoc a b h e z c.h y.2,map_add]

#print axioms actualNativeTestOutgoingEval_pre31
#print axioms actualNativeTestOutgoingEval_check31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
