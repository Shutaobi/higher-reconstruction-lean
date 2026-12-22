import HigherReconstruction.DiagonalBRTVNativeTestPostMatchTarget31
import HigherReconstruction.DiagonalTransportTower

/-! The check map of the transported native Test is the old check
map postcomposed on the same probe and in the same degree by the
closed forward arrow of the same target Match. This is the required
pointwise compatibility before using Match.post_quasi. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Test
open DiagonalTriangle DiagonalTower
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z W : S} (c : L.Test X Y Z) (m : L.Match Z W)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 100000

theorem postMatchTarget_checkApp31 (U : S) (n : ℤ)
    (z : (mappingCone (Table.post U c.f)).X n) :
    ((postMatchTarget31 c m).check U).app n z =
      ((Table.post U m.f).comp (c.check U)).app n z := by
  rcases z with ⟨x,y⟩
  change L.m (zero_add n) (L.m (zero_add (0:ℤ)) m.f.val c.i.val) x +
      L.m (show (-1:ℤ)+(n+1)=n by omega) (L.m (zero_add (-1:ℤ)) m.f.val c.h) y =
    L.m (zero_add n) m.f.val (L.m (zero_add n) c.i.val x +
      L.m (show (-1:ℤ)+(n+1)=n by omega) c.h y)
  exact (congrArg₂ HAdd.hAdd
    (L.reassoc (zero_add (0:ℤ)) (zero_add n) (zero_add n) (zero_add n) m.f.val c.i.val x)
    (L.reassoc (zero_add (-1:ℤ)) (show (-1:ℤ)+(n+1)=n by omega)
      (show (-1:ℤ)+(n+1)=n by omega) (zero_add n) m.f.val c.h y)).trans
    (map_add (L.m (zero_add n) m.f.val) _ _).symm

theorem postMatchTarget_represents31 (hc : c.represents) :
    (postMatchTarget31 c m).represents := by
  intro U
  exact ((m.post_quasi U).comp (hc U)).congr
    (fun n z => (postMatchTarget_checkApp31 c m U n z).symm)

#print axioms postMatchTarget_checkApp31
#print axioms postMatchTarget_represents31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
