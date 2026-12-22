import HigherReconstruction.DiagonalBRTVNativeSingletonRightRep31

/-! Precomposition with the selected closed attaching word in any
actual right dg module. This is the same coefficientwise action,
including the exact closed condition, with no formal object replacement. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalTower DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w}
variable {L : Table.{u,v,w} k S} {X Y : S}
variable (f : L.ZMap X Y 0)
variable {N P : ModuleR (singletonRightSource31 L)}

def singletonRightAttaching31 (N : ModuleR (singletonRightSource31 L)) :
    Chain (N.c Y) (N.c X) where
  app n := N.act n 0 n (add_zero n) f.val
  comm n x := by
    have hf : ((singletonRightSource31 L).arrows X Y).d 0 f.val = 0 := f.property
    rw [act_d,hf,map_zero,LinearMap.zero_apply]
    simp [twist]

theorem singletonRightAttaching_natural31 (η : Natural N P)
    (n : ℤ) (x : (N.c Y).X n) :
    (η.atObj X).app n ((singletonRightAttaching31 f N).app n x) =
      (singletonRightAttaching31 f P).app n ((η.atObj Y).app n x) :=
  η.natural (X:=X) (Y:=Y) n 0 n (add_zero n) f.val x

#print axioms singletonRightAttaching31
#print axioms singletonRightAttaching_natural31
end HigherReconstruction.PointRecovery.Morita.Table
end
