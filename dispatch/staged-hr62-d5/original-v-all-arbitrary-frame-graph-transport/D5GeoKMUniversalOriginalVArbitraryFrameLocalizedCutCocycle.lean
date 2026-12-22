import D5GeoKMUniversalOriginalVArbitraryFrameLocalizedRead
import D5GeoKMLocalizedActualGraphCut

/-! The actual affine graph kernel cut for any of the sixteen literal
original v frames, after any specified principal localization, agrees
with localization of that same whole frame kernel cut. Arbitrary pairs
transport by the original ambient switch; arbitrary triangles commute
on their true common localization, including double flips. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual

open W4Universal OriginalRatioAmbient
universe u

def originalVFrameTripleSlots (f g h : Fin 4 → Bool) : Finset (Fin 4) :=
  originalVFrameDiff f g ∪ originalVFrameDiff f h

theorem originalVFrameTriple_other_slots (f g h : Fin 4 → Bool) :
    originalVFrameDiff g h ⊆ originalVFrameTripleSlots f g h := by
  intro j hj
  have hgh := (originalVFrameDiff_mem g h j).mp hj
  change j ∈ originalVFrameDiff f g ∪ originalVFrameDiff f h
  apply Finset.mem_union.mpr
  by_cases hfg : f j = g j
  · exact Or.inr ((originalVFrameDiff_mem f h j).mpr (fun hfh => hgh (hfg.symm.trans hfh)))
  · exact Or.inl ((originalVFrameDiff_mem f g j).mpr hfg)

variable (K : Type u) [Field K] [CharZero K]

abbrev OriginalVActualFrameLocalizedCut (f : Fin 4 → Bool) (J : Finset (Fin 4)) :=
  AmbientOverlap K J ⧸ RingHom.ker (originalVActualFrameLocalizedRead K f J)

def originalVActualFrameLocalizedCutMk (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    AmbientOverlap K J →+* OriginalVActualFrameLocalizedCut K f J :=
  Ideal.Quotient.mk (RingHom.ker (originalVActualFrameLocalizedRead K f J))

private theorem originalVActualFrameLocalizedRead_factor (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    (originalVActualFrameLocalizedRead K f J).comp (ambientOpen K J) = actualOriginalVFrameRead K f :=
  RingHom.ext (originalVActualFrameLocalizedRead_original K f J)

def originalVActualFrameLocalizedCutOwnEquiv (f : Fin 4 → Bool) (J : Finset (Fin 4)) :
    OriginalVActualFrameLocalizedCut K f J ≃+*
      ActualGraphCut.CutAway (actualOriginalVFrameRead K f) (switchDenominator K J) :=
  ActualGraphCut.localAffineCutEquiv (actualOriginalVFrameRead K f) (switchDenominator K J)
    (originalVActualFrameLocalizedRead K f J) (originalVActualFrameLocalizedRead_factor K f J)

theorem originalVActualFrameLocalizedCutOwnEquiv_read (f : Fin 4 → Bool) (J : Finset (Fin 4))
    (a : Ambient K) :
    originalVActualFrameLocalizedCutOwnEquiv K f J
      (originalVActualFrameLocalizedCutMk K f J (ambientOpen K J a)) =
        algebraMap (ActualOriginalVFrameCut K f)
          (ActualGraphCut.CutAway (actualOriginalVFrameRead K f) (switchDenominator K J))
          (Ideal.Quotient.mk (RingHom.ker (actualOriginalVFrameRead K f)) a) :=
  ActualGraphCut.localAffineCutEquiv_original (actualOriginalVFrameRead K f) (switchDenominator K J)
    (originalVActualFrameLocalizedRead K f J) (originalVActualFrameLocalizedRead_factor K f J) a

theorem originalVActualFrameLocalizedCut_same_kernel (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) :
    Ideal.comap (partialAmbientSwitch K J (originalVFrameDiff f g))
        (RingHom.ker (originalVActualFrameLocalizedRead K g J)) =
      RingHom.ker (originalVActualFrameLocalizedRead K f J) := by
  rw [RingHom.comap_ker, originalVActualFrameLocalizedRead_same_switch K f g J hfg]

def originalVActualFrameLocalizedCutTransition (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) :
    OriginalVActualFrameLocalizedCut K f J ≃+* OriginalVActualFrameLocalizedCut K g J :=
  ActualGraphCut.transportAffineCut (originalVActualFrameLocalizedRead K f J)
    (originalVActualFrameLocalizedRead K g J)
    (originalPartialAmbientSwitchEquiv K J (originalVFrameDiff f g) hfg)
    (originalVActualFrameLocalizedRead_same_switch K f g J hfg)

theorem originalVActualFrameLocalizedCutTransition_mk (f g : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) (a : AmbientOverlap K J) :
    originalVActualFrameLocalizedCutTransition K f g J hfg (originalVActualFrameLocalizedCutMk K f J a) =
      originalVActualFrameLocalizedCutMk K g J (partialAmbientSwitch K J (originalVFrameDiff f g) a) :=
  ActualGraphCut.transportAffineCut_mk (originalVActualFrameLocalizedRead K f J)
    (originalVActualFrameLocalizedRead K g J)
    (originalPartialAmbientSwitchEquiv K J (originalVFrameDiff f g) hfg)
    (originalVActualFrameLocalizedRead_same_switch K f g J hfg) a

theorem originalVActualFrameLocalizedCut_cocycle (f g h : Fin 4 → Bool) (J : Finset (Fin 4))
    (hfg : originalVFrameDiff f g ⊆ J) (hgh : originalVFrameDiff g h ⊆ J) (hfh : originalVFrameDiff f h ⊆ J) :
    (originalVActualFrameLocalizedCutTransition K g h J hgh).toRingHom.comp
        (originalVActualFrameLocalizedCutTransition K f g J hfg).toRingHom =
      (originalVActualFrameLocalizedCutTransition K f h J hfh).toRingHom := by
  let L := originalVFrameDiff f g
  let M := originalVFrameDiff g h
  let N := originalVFrameDiff f h
  apply Ideal.Quotient.ringHom_ext
  apply RingHom.ext
  intro a
  change originalVActualFrameLocalizedCutTransition K g h J hgh
      (originalVActualFrameLocalizedCutTransition K f g J hfg (originalVActualFrameLocalizedCutMk K f J a)) =
    originalVActualFrameLocalizedCutTransition K f h J hfh (originalVActualFrameLocalizedCutMk K f J a)
  rw [originalVActualFrameLocalizedCutTransition_mk K f g J hfg,
    originalVActualFrameLocalizedCutTransition_mk K g h J hgh,
    originalVActualFrameLocalizedCutTransition_mk K f h J hfh]
  have he := DFunLike.congr_fun (partialAmbientSwitch_xor_comp K J L M hfg) a
  change partialAmbientSwitch K J M (partialAmbientSwitch K J L a) =
    partialAmbientSwitch K J (switchXor L M) a at he
  change originalVActualFrameLocalizedCutMk K h J (partialAmbientSwitch K J M (partialAmbientSwitch K J L a)) =
    originalVActualFrameLocalizedCutMk K h J (partialAmbientSwitch K J N a)
  exact congrArg (originalVActualFrameLocalizedCutMk K h J)
    (he.trans (congrArg (fun W => partialAmbientSwitch K J W a) (originalVFrameDiff_xor f g h)))

#print axioms originalVFrameTriple_other_slots
#print axioms originalVActualFrameLocalizedCutOwnEquiv_read
#print axioms originalVActualFrameLocalizedCut_same_kernel
#print axioms originalVActualFrameLocalizedCutTransition_mk
#print axioms originalVActualFrameLocalizedCut_cocycle

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
