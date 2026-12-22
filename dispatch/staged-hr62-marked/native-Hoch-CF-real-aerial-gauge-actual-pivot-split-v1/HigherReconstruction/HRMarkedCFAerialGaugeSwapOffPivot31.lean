import HigherReconstruction.HRMarkedCFAerialGaugeSwapPrimitive31

/-! The full original gauge-change jet away from its two pivot
columns: fixing those two directions, every actual tangent slot is
multiplied by the reciprocal of the new pivot height. This uses
the same printed normalization as the actual propagator. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 145000

def cfCFAerialSwapGaugeDirection31 (i : Fin b) (x : OpenChart K b m) (w : Chart K b m) :
    Chart K b m :=
  cfNormalizeRawVelocity31 (cfCFAerialSwapConfig31 i x) (cfCFAerialSwapVelocity31 i w)

omit [Field K] [LinearOrder K] in
theorem cfCFAerialSwapVelocity_other31 (i j : Fin b) (h : j ≠ i) (w : Chart K b m) :
    (cfCFAerialSwapVelocity31 i w).air j.succ = (w (.inl (j,false)),w (.inl (j,true))) := by
  have e0 : j.succ ≠ (0 : Fin (b+1)) := by
    intro e
    have h := congrArg Fin.val e
    change j.val+1=0 at h
    omega
  have ei : j.succ ≠ i.succ := by
    intro e
    apply h
    apply Fin.ext
    have h := congrArg Fin.val e
    change j.val+1=i.val+1 at h
    omega
  change speed w (Equiv.swap 0 i.succ j.succ) = _
  rw [Equiv.swap_apply_of_ne_of_ne e0 ei]

theorem cfCFAerialSwapGaugeDirection_offPivot31 (i : Fin b) (x : OpenChart K b m) (w : Chart K b m)
    (hx : w (.inl (i,false))=0) (hy : w (.inl (i,true))=0) :
    cfCFAerialSwapGaugeDirection31 i x w =
      fun j => w j/x.val (.inl (i,true)) := by
  let U := cfCFAerialSwapConfig31 i x
  let W := cfCFAerialSwapVelocity31 i w
  let v := x.val (.inl (i,true))
  have hU : (U.air 0).2 = v := congrArg Prod.snd (cfCFAerialSwapConfig_zero31 i x)
  have hW : W.air 0 = 0 := by
    rw [show W.air 0 = (w (.inl (i,false)),w (.inl (i,true))) from cfCFAerialSwapVelocity_zero31 i w,hx,hy]
    rfl
  have hWi : W.air i.succ = 0 := cfCFAerialSwapVelocity_pivot31 i w
  funext j
  rcases j with ⟨j,c⟩ | j
  · by_cases e : j = i
    · subst j
      cases c
      · change ((W.air i.succ).1-(W.air 0).1-(W.air 0).2 *
          (aerial (cfNormalizeAffineRaw31 U) i.succ).1)/(U.air 0).2 = w (.inl (i,false))/v
        simp only [hWi,hW,hx,hU,Prod.fst_zero,Prod.snd_zero,zero_mul,sub_zero]
      · change ((W.air i.succ).2-(W.air 0).2 *
          (aerial (cfNormalizeAffineRaw31 U) i.succ).2)/(U.air 0).2 = w (.inl (i,true))/v
        simp only [hWi,hW,hy,hU,Prod.snd_zero,zero_mul,sub_zero]
    · have hWj : W.air j.succ = (w (.inl (j,false)),w (.inl (j,true))) :=
        cfCFAerialSwapVelocity_other31 i j e w
      cases c
      · change ((W.air j.succ).1-(W.air 0).1-(W.air 0).2 *
          (aerial (cfNormalizeAffineRaw31 U) j.succ).1)/(U.air 0).2 = w (.inl (j,false))/v
        simp only [hWj,hW,hU,Prod.fst_zero,Prod.snd_zero,zero_mul,sub_zero]
      · change ((W.air j.succ).2-(W.air 0).2 *
          (aerial (cfNormalizeAffineRaw31 U) j.succ).2)/(U.air 0).2 = w (.inl (j,true))/v
        simp only [hWj,hW,hU,Prod.snd_zero,zero_mul,sub_zero]
  · change (w (.inr j)-(W.air 0).1-(W.air 0).2 * cfNormalizeAffineRaw31 U (.inr j))/
      (U.air 0).2 = w (.inr j)/v
    simp only [hW,hU,Prod.fst_zero,Prod.snd_zero,zero_mul,sub_zero]

#print axioms cfCFAerialSwapVelocity_other31
#print axioms cfCFAerialSwapGaugeDirection_offPivot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
