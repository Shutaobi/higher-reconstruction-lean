import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeCells31
import HigherReconstruction.DiagonalBRTVNativeSizedRightHom31

/-! A homogeneous right map out of the same literal two-term cone
is determined by the images of its genuine two generators. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31
universe u v
variable {k : Type u} [Field k] {S : Type v}
variable {L : Table.{u,v,v} k S} {X Y : S}
variable {f : L.ZMap X Y 0} {N : ModuleR (singletonRightSource31 L)} {r : ℤ}

def singletonRightConeReadHead31 (F : (maps (singletonRightCone31 f) N).X r) :
    (N.c Y).X r :=
  F.val Y 0 r ⟨add_zero r⟩ (singletonRightConeHead31 f)

def singletonRightConeReadTail31 (F : (maps (singletonRightCone31 f) N).X r) :
    (N.c X).X (r-1) :=
  F.val X (-1) (r-1) ⟨by omega⟩ (singletonRightConeTail31 f)

theorem singletonRightConeRead_entry31
    (F : (maps (singletonRightCone31 f) N).X r)
    (U : S) {n t : ℤ} (e : r+n=t) (p : ((singletonRightCone31 f).c U).X n) :
    F.val U n t ⟨e⟩ p =
      N.act (X:=U) (Y:=Y) r n t e p.1 (singletonRightConeReadHead31 F) +
      N.act (X:=U) (Y:=X) (r-1) (n+1) t (by omega) p.2 (singletonRightConeReadTail31 F) := by
  have hp : p = (p.1,0) + (0,p.2) := by
    change p = (p.1 + 0,0 + p.2)
    exact Prod.ext (add_zero p.1).symm (zero_add p.2).symm
  have h₁ := F.property (X:=U) (Y:=Y) (zero_add n) (add_zero r) e e p.1
    (singletonRightConeHead31 f)
  have h₂ := F.property (X:=U) (Y:=X) (show (-1:ℤ)+(n+1)=n by omega)
    (show (r:ℤ)+(-1)=r-1 by omega) e (show (r-1)+(n+1)=t by omega) p.2
    (singletonRightConeTail31 f)
  rw [singletonRightConeHead_act31] at h₁
  rw [singletonRightConeTail_act31] at h₂
  calc
    F.val U n t ⟨e⟩ p = F.val U n t ⟨e⟩ ((p.1,0) + (0,p.2)) := congrArg _ hp
    _ = F.val U n t ⟨e⟩ (p.1,0) + F.val U n t ⟨e⟩ (0,p.2) := map_add _ _ _
    _ = _ := congrArg₂ (·+·) h₁ h₂

theorem singletonRightConeRead_ext31
    {F G : (maps (singletonRightCone31 f) N).X r}
    (hY : singletonRightConeReadHead31 F = singletonRightConeReadHead31 G)
    (hX : singletonRightConeReadTail31 F = singletonRightConeReadTail31 G) : F = G := by
  apply graded_ext
  intro U n t e x
  rw [singletonRightConeRead_entry31,singletonRightConeRead_entry31,hY,hX]

#print axioms singletonRightConeRead_entry31
#print axioms singletonRightConeRead_ext31
end HigherReconstruction.PointRecovery.Morita.Table
end
