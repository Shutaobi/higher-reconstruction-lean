import HigherReconstruction.DiagonalBRTVTest
import HigherReconstruction.DiagonalEnhancementAction

/-! Postcompose the actual inclusion and null-homotopy of a native
cone Test by the same closed forward arrow of a target Match.
The input differential and the first closed arrow are unchanged. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Test
universe u v w
variable {k : Type u} [Field k] {S : Type w} {L : Table.{u,v,w} k S}
variable {X Y Z W : S} (c : L.Test X Y Z) (m : L.Match Z W)
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 100000

theorem postMatchTarget_dh31 :
    (L.hom X W).d (-1) (L.m (zero_add (-1:ℤ)) m.f.val c.h) =
      L.m (zero_add (0:ℤ)) (L.zcomp (zero_add (0:ℤ)) m.f c.i).val c.f.val := by
  calc
    _ = L.m (zero_add (0:ℤ)) m.f.val ((L.hom X Z).d (-1) c.h) :=
      (Table.post X m.f).comm (-1) c.h
    _ = L.m (zero_add (0:ℤ)) m.f.val (L.m (zero_add (0:ℤ)) c.i.val c.f.val) :=
      congrArg (fun x : (L.hom X Z).X 0 => L.m (zero_add (0:ℤ)) m.f.val x) c.dh
    _ = _ := (L.reassoc (zero_add (0:ℤ)) (zero_add (0:ℤ)) (zero_add (0:ℤ))
      (zero_add (0:ℤ)) m.f.val c.i.val c.f.val).symm

def postMatchTarget31 : L.Test X Y W where
  f := c.f
  i := L.zcomp (zero_add (0:ℤ)) m.f c.i
  h := L.m (zero_add (-1:ℤ)) m.f.val c.h
  dh := postMatchTarget_dh31 c m

theorem postMatchTarget_first31 : (postMatchTarget31 c m).f = c.f := rfl

#print axioms postMatchTarget_dh31
#print axioms postMatchTarget31
#print axioms postMatchTarget_first31
end HigherReconstruction.PointRecovery.Morita.Table.Test
end
