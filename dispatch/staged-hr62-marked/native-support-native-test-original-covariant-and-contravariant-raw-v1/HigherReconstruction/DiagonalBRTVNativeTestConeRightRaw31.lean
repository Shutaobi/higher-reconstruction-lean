import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementHom

/-! Original two-coordinate cone right composition on arbitrary
homogeneous cochains, needed also when the right cochain is the
specified Test null-homotopy, not a closed map. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
open PointRecovery.Morita DiagonalTriangle DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
    {X Y Z U V : S} (c : L.Test X Y Z)
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 150000

def actualNativeTestConeRightRaw31 {p q n : ℤ} (e : p+q=n)
    (x : (mappingCone (Table.post V c.f)).X p) (z : (L.hom U V).X q) :
    (mappingCone (Table.post U c.f)).X n :=
  (L.m e x.1 z,L.m (show p+1+q=n+1 by omega) x.2 z)

theorem actualNativeTestConeRightRaw_eval31 {p q n : ℤ} (e : p+q=n)
    (x : (mappingCone (Table.post V c.f)).X p) (z : (L.hom U V).X q) :
    (c.check U).app n (actualNativeTestConeRightRaw31 c e x z) =
      L.m e ((c.check V).app p x) z := by
  have e' : p+1+q=n+1 := by omega
  have s : -1+(p+1)=p := by omega
  have t : -1+(n+1)=n := by omega
  change L.m (zero_add n) c.i.val (L.m e x.1 z) + L.m t c.h (L.m e' x.2 z) =
    L.m e (L.m (zero_add p) c.i.val x.1 + L.m s c.h x.2) z
  rw [← L.reassoc (zero_add p) e e (zero_add n) c.i.val x.1 z,
    ← L.reassoc s e e' t c.h x.2 z,map_add,LinearMap.add_apply]

#print axioms actualNativeTestConeRightRaw31
#print axioms actualNativeTestConeRightRaw_eval31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
