import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeRead31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightAttaching31
import HigherReconstruction.DiagonalBRTVNativeSizedRightLeibniz31
import HigherReconstruction.DiagonalBRTVRightTwoCellBoundaryDetect31

/-! The degrees zero and minus one of the genuine map commutator on
the two literal cone cells. Explicit target degrees avoid implicit
identification of the negative successor carriers by HAdd. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalWeights DiagonalNativeSizedRight31
open DiagonalTower (twoCellDAt31)
universe u v
variable {k : Type u} [Field k] {S : Type v}
variable {L : Table.{u,v,v} k S} {X Y : S}
variable {f : L.ZMap X Y 0} {N : ModuleR (singletonRightSource31 L)}

theorem singletonRightConeRead_dHead31 {r : ℤ}
    (F : (maps (singletonRightCone31 f) N).X r) :
    singletonRightConeReadHead31 ((maps (singletonRightCone31 f) N).d r F) =
      (N.c Y).d r (singletonRightConeReadHead31 F) := by
  have h := maps_d F Y (add_zero r) (singletonRightConeHead31 f)
  rw [singletonRightConeHead_d31,map_zero,
    DiagonalNativeSizedRight31.twist_zero,sub_zero] at h
  exact h

theorem singletonRightConeRead_dZeroTail31
    (F : (maps (singletonRightCone31 f) N).X 0) :
    singletonRightConeReadTail31 ((maps (singletonRightCone31 f) N).d 0 F) =
      twoCellDAt31 (N.c X) (show (-1:ℤ)+1=0 by decide) (singletonRightConeReadTail31 F) -
        (singletonRightAttaching31 f N).app 0 (singletonRightConeReadHead31 F) := by
  have h := maps_d F X (zero_add (-1:ℤ)) (singletonRightConeTail31 f)
  have hf := F.property (X:=X) (Y:=Y) (zero_add 0) (zero_add 0) (zero_add 0)
    (zero_add 0) f.val (singletonRightConeHead31 f)
  change singletonRightConeReadTail31 ((maps (singletonRightCone31 f) N).d 0 F) =
    twoCellDAt31 (N.c X) (show (-1:ℤ)+1=0 by decide) (singletonRightConeReadTail31 F) -
      twist 0 (F.val X 0 0 ⟨zero_add 0⟩ (((singletonRightCone31 f).c X).d (-1)
        (singletonRightConeTail31 f))) at h
  rw [singletonRightConeTail_d31,hf] at h
  exact h

theorem singletonRightConeRead_dMinusOneTail31
    (F : (maps (singletonRightCone31 f) N).X (-1)) :
    singletonRightConeReadTail31 ((maps (singletonRightCone31 f) N).d (-1) F) =
      twoCellDAt31 (N.c X) (show (-2:ℤ)+1=(-1) by decide) (singletonRightConeReadTail31 F) +
        (singletonRightAttaching31 f N).app (-1) (singletonRightConeReadHead31 F) := by
  have h := maps_d F X (show (-1:ℤ)+(-1)=-2 by decide) (singletonRightConeTail31 f)
  have hf := F.property (X:=X) (Y:=Y) (zero_add 0) (add_zero (-1)) (add_zero (-1))
    (add_zero (-1)) f.val (singletonRightConeHead31 f)
  change singletonRightConeReadTail31 ((maps (singletonRightCone31 f) N).d (-1) F) =
    twoCellDAt31 (N.c X) (show (-2:ℤ)+1=(-1) by decide) (singletonRightConeReadTail31 F) -
      twist (-1) (F.val X 0 (-1) ⟨add_zero (-1)⟩ (((singletonRightCone31 f).c X).d (-1)
        (singletonRightConeTail31 f))) at h
  rw [singletonRightConeTail_d31,hf] at h
  exact h.trans (sub_neg_eq_add _ _)

#print axioms singletonRightConeRead_dHead31
#print axioms singletonRightConeRead_dZeroTail31
#print axioms singletonRightConeRead_dMinusOneTail31
end HigherReconstruction.PointRecovery.Morita.Table
end
