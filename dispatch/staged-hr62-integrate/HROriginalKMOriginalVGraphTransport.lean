import HROriginalKMOriginalVGraphAmbientRead

/-!
The literal original graph restriction between arbitrary standard
frames comes from an actual quotient of the raw ambient switch.  All
composition is placed under an explicitly surjective ambient read,
so no independent or abstract graph transition is assumed.
-/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphTransport

open W4Universal UniversalResidual HROriginalResidualAmbientFrameSlots HROriginalResidualAmbientRingTransport
open HROriginalSecondOriginalVFrameUnion HROriginalKMOriginalVGraphAmbientRead
universe u
variable (K : Type u) [Field K] [CharZero K]

def originalGraphTransport (f g : Frame) (I J : Finset (Fin 4))
    (hIJ : I ⊆ J) (hfg : frameDiff f g ⊆ J) :
    OriginalFrameSlotOpen K f I →+* OriginalFrameSlotOpen K g J :=
  (originalGraphLocalizedOwnSwitch K f g J hfg).toRingHom.comp (originalFrameSlotRestrict K f I J hIJ)

theorem originalGraphTransport_ambient (f g : Frame) (I J : Finset (Fin 4))
    (hIJ : I ⊆ J) (hfg : frameDiff f g ⊆ J) (a : AmbientOverlap K I) :
    originalGraphTransport K f g I J hIJ hfg (originalGraphLocalizedAmbientRead K f I a) =
      originalGraphLocalizedAmbientRead K g J (rawAmbientTransport K I J (frameDiff f g) hIJ a) := by
  have h := DFunLike.congr_fun (originalGraphLocalizedAmbientRead_refine K f I J hIJ) a
  change originalFrameSlotRestrict K f I J hIJ (originalGraphLocalizedAmbientRead K f I a) =
    originalGraphLocalizedAmbientRead K f J (ambientOverlapRefinement K I J hIJ a) at h
  change originalGraphLocalizedOwnSwitch K f g J hfg
      (originalFrameSlotRestrict K f I J hIJ (originalGraphLocalizedAmbientRead K f I a)) = _
  rw [h]
  exact originalGraphLocalizedOwnSwitch_ambient K f g J hfg _

theorem originalGraphTransport_diag (f : Frame) (J : Finset (Fin 4))
    (hJJ : J ⊆ J) (hff : frameDiff f f ⊆ J) :
    originalGraphTransport K f f J J hJJ hff = RingHom.id _ := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := originalGraphLocalizedAmbientRead_surjective K f J z
  rw [originalGraphTransport_ambient, rawAmbientTransport_id K J _ hJJ (frameDiff_self f)]
  rfl

theorem originalGraphTransport_comp (f g h : Frame) (I J N : Finset (Fin 4))
    (hIJ : I ⊆ J) (hJN : J ⊆ N)
    (hfg : frameDiff f g ⊆ J) (hgh : frameDiff g h ⊆ N) (hfh : frameDiff f h ⊆ N) :
    (originalGraphTransport K g h J N hJN hgh).comp (originalGraphTransport K f g I J hIJ hfg) =
      originalGraphTransport K f h I N (hIJ.trans hJN) hfh := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := originalGraphLocalizedAmbientRead_surjective K f I z
  change originalGraphTransport K g h J N hJN hgh
      (originalGraphTransport K f g I J hIJ hfg (originalGraphLocalizedAmbientRead K f I a)) = _
  rw [originalGraphTransport_ambient, originalGraphTransport_ambient, originalGraphTransport_ambient]
  have hre := DFunLike.congr_fun (rawAmbientTransport_comp K I J N (frameDiff f g) (frameDiff g h) hIJ hJN hfg) a
  change rawAmbientTransport K J N (frameDiff g h) hJN (rawAmbientTransport K I J (frameDiff f g) hIJ a) =
    rawAmbientTransport K I N (switchXor (frameDiff f g) (frameDiff g h)) (hIJ.trans hJN) a at hre
  rw [frameDiff_xor] at hre
  exact congrArg (originalGraphLocalizedAmbientRead K h N) hre

theorem originalGraphTransport_after_refine (f g : Frame) (I J N : Finset (Fin 4))
    (hIJ : I ⊆ J) (hJN : J ⊆ N) (hfg : frameDiff f g ⊆ N) :
    (originalGraphTransport K f g J N hJN hfg).comp (originalFrameSlotRestrict K f I J hIJ) =
      originalGraphTransport K f g I N (hIJ.trans hJN) hfg := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := originalGraphLocalizedAmbientRead_surjective K f I z
  change originalGraphTransport K f g J N hJN hfg
      (originalFrameSlotRestrict K f I J hIJ (originalGraphLocalizedAmbientRead K f I a)) = _
  have hre := DFunLike.congr_fun (originalGraphLocalizedAmbientRead_refine K f I J hIJ) a
  change originalFrameSlotRestrict K f I J hIJ (originalGraphLocalizedAmbientRead K f I a) =
    originalGraphLocalizedAmbientRead K f J (ambientOverlapRefinement K I J hIJ a) at hre
  rw [hre, originalGraphTransport_ambient, originalGraphTransport_ambient]
  have hR := DFunLike.congr_fun (ambientRefine_comp K I J N hIJ hJN) a
  exact congrArg (fun t => originalGraphLocalizedAmbientRead K g N
    (partialAmbientSwitch K N (frameDiff f g) t)) hR

theorem originalGraphTransport_before_refine (f g : Frame) (I J N : Finset (Fin 4))
    (hIJ : I ⊆ J) (hJN : J ⊆ N) (hfg : frameDiff f g ⊆ J) :
    (originalFrameSlotRestrict K g J N hJN).comp (originalGraphTransport K f g I J hIJ hfg) =
      originalGraphTransport K f g I N (hIJ.trans hJN) (hfg.trans hJN) := by
  apply RingHom.ext
  intro z
  obtain ⟨a, rfl⟩ := originalGraphLocalizedAmbientRead_surjective K f I z
  change originalFrameSlotRestrict K g J N hJN
      (originalGraphTransport K f g I J hIJ hfg (originalGraphLocalizedAmbientRead K f I a)) = _
  rw [originalGraphTransport_ambient, originalGraphTransport_ambient]
  have hRead := DFunLike.congr_fun (originalGraphLocalizedAmbientRead_refine K g J N hJN)
    (rawAmbientTransport K I J (frameDiff f g) hIJ a)
  change originalFrameSlotRestrict K g J N hJN
      (originalGraphLocalizedAmbientRead K g J (rawAmbientTransport K I J (frameDiff f g) hIJ a)) =
    originalGraphLocalizedAmbientRead K g N
      (ambientOverlapRefinement K J N hJN (rawAmbientTransport K I J (frameDiff f g) hIJ a)) at hRead
  rw [hRead]
  have hNat := DFunLike.congr_fun (ambientOverlapRefinement_switch K J N (frameDiff f g) hJN hfg)
    (ambientOverlapRefinement K I J hIJ a)
  have hRef := DFunLike.congr_fun (ambientRefine_comp K I J N hIJ hJN) a
  exact congrArg (originalGraphLocalizedAmbientRead K g N) (hNat.trans
    (congrArg (partialAmbientSwitch K N (frameDiff f g)) hRef))

#print axioms originalGraphTransport_ambient
#print axioms originalGraphTransport_diag
#print axioms originalGraphTransport_comp
#print axioms originalGraphTransport_after_refine
#print axioms originalGraphTransport_before_refine

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.OriginalRatioAmbient.HROriginalKMOriginalVGraphTransport
