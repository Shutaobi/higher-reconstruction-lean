import HigherReconstruction.DiagonalBRTVNativeOutgoingPair31
import HigherReconstruction.DiagonalBRTVNativeTestConeRightRaw31

/-! Actual evaluation of an arbitrary outgoing pair on the two
original cone coordinates. Both input variables remain linear
on the original cochain groups. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z) (W : S)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestOutgoingEval31 {p q n : ℤ} (e : p+1+q=n) :
    (actualNativeOutgoingPair31 (Table.pre W c.f)).X p →ₗ[k]
      (mappingCone (Table.post U c.f)).X q →ₗ[k] (L.hom U W).X n where
  toFun a := ((L.m e a.1).comp (LinearMap.fst _ _ _)) +
    ((L.m (show p+(q+1)=n by omega) a.2).comp (LinearMap.snd _ _ _))
  map_add' a b := by
    ext y
    have e' : p+(q+1)=n := by omega
    change L.m e (a.1+b.1) y.1 + L.m e' (a.2+b.2) y.2 =
      (L.m e a.1 y.1+L.m e' a.2 y.2)+(L.m e b.1 y.1+L.m e' b.2 y.2)
    simp only [map_add,LinearMap.add_apply]
    abel
  map_smul' r a := by
    ext y
    have e' : p+(q+1)=n := by omega
    change L.m e (r • a.1) y.1 + L.m e' (r • a.2) y.2 =
      r • (L.m e a.1 y.1+L.m e' a.2 y.2)
    simp only [map_smul,LinearMap.smul_apply,smul_add]

theorem actualNativeTestOutgoingEval_read31 {p q n : ℤ} (e : p+1+q=n)
    (a : (actualNativeOutgoingPair31 (Table.pre W c.f)).X p)
    (y : (mappingCone (Table.post U c.f)).X q) :
    actualNativeTestOutgoingEval31 c W e a y =
      L.m e a.1 y.1 + L.m (show p+(q+1)=n by omega) a.2 y.2 := rfl

#print axioms actualNativeTestOutgoingEval31
#print axioms actualNativeTestOutgoingEval_read31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
