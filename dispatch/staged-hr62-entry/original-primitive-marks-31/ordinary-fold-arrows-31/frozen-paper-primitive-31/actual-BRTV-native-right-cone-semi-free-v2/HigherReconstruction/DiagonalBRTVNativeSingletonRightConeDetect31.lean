import HigherReconstruction.DiagonalBRTVNativeSingletonRightConePack31
import HigherReconstruction.DiagonalBRTVNativeSingletonRightConeDelta31
import HigherReconstruction.DiagonalBRTVNativeSizedRightClosedPost31
import HigherReconstruction.DiagonalBRTVRightTwoCellBoundaryDetect31

/-! Actual h-projectivity (the injectivity-on-degree-zero-class piece)
of a literal cone of two singletons, not inferred for arbitrary modules. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table
open DiagonalRight DiagonalNativeSizedRight31
open DiagonalTower (twoCellDAt31)
universe u v
variable {k : Type u} [Field k] {S : Type v} {L : Table.{u,v,v} k S}
variable {X Y : S} {f : L.ZMap X Y 0}
variable {N P : ModuleR (singletonRightSource31 L)}

theorem singletonRightConeRead_postHead31 (η : Natural N P) {r : ℤ}
    (F : (maps (singletonRightCone31 f) N).X r) :
    singletonRightConeReadHead31 (times (zero_add r) (closedMap η) F) =
      (η.atObj Y).app r (singletonRightConeReadHead31 F) :=
  closedPost_at31 η F Y (add_zero r) (singletonRightConeHead31 f)

theorem singletonRightConeRead_postTail31 (η : Natural N P) {r : ℤ}
    (F : (maps (singletonRightCone31 f) N).X r) :
    singletonRightConeReadTail31 (times (zero_add r) (closedMap η) F) =
      (η.atObj X).app (r-1) (singletonRightConeReadTail31 F) :=
  closedPost_at31 η F X (by omega) (singletonRightConeTail31 f)

theorem singletonRightCone_postBoundary_detect31 (η : Natural N P) (hq : η.QuasiIso)
    (F : (maps (singletonRightCone31 f) N).X 0)
    (hF : (maps (singletonRightCone31 f) N).d 0 F = 0)
    (G : (maps (singletonRightCone31 f) P).X (-1))
    (hG : (maps (singletonRightCone31 f) P).d (-1) G =
      times (zero_add (0:ℤ)) (closedMap η) F) :
    ∃ J : (maps (singletonRightCone31 f) N).X (-1),
      (maps (singletonRightCone31 f) N).d (-1) J = F := by
  have hx := (singletonRightConeRead_dHead31 F).symm
  rw [hF] at hx
  change (N.c Y).d 0 (singletonRightConeReadHead31 F) =
    (0 : ((singletonRightCone31 f).c Y).X 0 →ₗ[k] (N.c Y).X 1) (singletonRightConeHead31 f) at hx
  rw [LinearMap.zero_apply] at hx
  have hy := (singletonRightConeRead_dZeroTail31 F).symm
  rw [hF] at hy
  change twoCellDAt31 (N.c X) (show (-1:ℤ)+1=0 by decide) (singletonRightConeReadTail31 F) -
    (singletonRightAttaching31 f N).app 0 (singletonRightConeReadHead31 F) =
      (0 : ((singletonRightCone31 f).c X).X (-1) →ₗ[k] (N.c X).X 0) (singletonRightConeTail31 f) at hy
  rw [LinearMap.zero_apply] at hy
  have hGY := (singletonRightConeRead_dHead31 G).symm
  rw [hG,singletonRightConeRead_postHead31] at hGY
  have hGX := (singletonRightConeRead_dMinusOneTail31 G).symm
  rw [hG,singletonRightConeRead_postTail31] at hGX
  have hGY' : twoCellDAt31 (P.c Y) (show (-1:ℤ)+1=0 by decide)
      (singletonRightConeReadHead31 G) = (η.atObj Y).app 0 (singletonRightConeReadHead31 F) := hGY
  obtain ⟨u,w,hu,hw⟩ := DiagonalTower.twoCellBoundary_detectAt31
    (show (-2:ℤ)+1=(-1) by decide) (show (-1:ℤ)+1=0 by decide)
    (fun n x => singletonRightAttaching_natural31 f η n x)
    (hq Y) (hq X) (singletonRightConeReadHead31 F) (singletonRightConeReadTail31 F)
    hx (sub_eq_zero.mp hy) (singletonRightConeReadHead31 G) (singletonRightConeReadTail31 G)
    hGY' hGX
  refine ⟨singletonRightConePack31 (f:=f) (-1) u w,?_⟩
  apply singletonRightConeRead_ext31
  · rw [singletonRightConeRead_dHead31,singletonRightConePack_head31]
    exact hu
  · rw [singletonRightConeRead_dMinusOneTail31,singletonRightConePack_head31,
      singletonRightConePack_tail31,hw]

#print axioms singletonRightConeRead_postHead31
#print axioms singletonRightConeRead_postTail31
#print axioms singletonRightCone_postBoundary_detect31
end HigherReconstruction.PointRecovery.Morita.Table
end
