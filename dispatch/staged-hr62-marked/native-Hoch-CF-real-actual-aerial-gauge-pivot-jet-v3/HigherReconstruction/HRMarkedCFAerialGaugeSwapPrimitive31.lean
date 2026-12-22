import HigherReconstruction.HRMarkedCFAerialGaugeOriginalRead31

/-! Change the actual first aerial point from the old 0 to an old
successor. Work in the very same raw configuration and first jet
used by the printed CF form, with the old affine parameters (0,1).
The reindexed old pivot becomes the two moving coordinates (−u/v,1/v). -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K] [LinearOrder K] {b m : ℕ}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 145000

def cfCFFixedRawChart31 (x : OpenChart K b m) : CFConfPlus31 K b m where
  air := aerial x.val
  real := fun j => x.val (.inr j)
  positive := x.property.1
  distinct := x.property.2.1
  ordered := x.property.2.2

def cfCFFixedRawVelocity31 (w : Chart K b m) : CFOriginalRawVelocity31 K b m where
  air := speed w
  ground := fun j => w (.inr j)

def cfCFAerialSwapConfig31 (i : Fin b) (x : OpenChart K b m) : CFConfPlus31 K b m :=
  cfCFAerialRelabel31 (Equiv.swap 0 i.succ) (cfCFFixedRawChart31 x)

def cfCFAerialSwapVelocity31 (i : Fin b) (w : Chart K b m) : CFOriginalRawVelocity31 K b m :=
  cfCFAerialRelabelVelocity31 (Equiv.swap 0 i.succ) (cfCFFixedRawVelocity31 w)

theorem cfCFAerialSwapConfig_zero31 (i : Fin b) (x : OpenChart K b m) :
    (cfCFAerialSwapConfig31 i x).air 0 = (x.val (.inl (i,false)),x.val (.inl (i,true))) := by
  change aerial x.val (Equiv.swap 0 i.succ 0) = _
  rw [Equiv.swap_apply_left]
  rfl

theorem cfCFAerialSwapConfig_pivot31 (i : Fin b) (x : OpenChart K b m) :
    (cfCFAerialSwapConfig31 i x).air i.succ = (0,1) := by
  change aerial x.val (Equiv.swap 0 i.succ i.succ) = _
  rw [Equiv.swap_apply_right]
  rfl

omit [LinearOrder K] in
theorem cfCFAerialSwapVelocity_zero31 (i : Fin b) (w : Chart K b m) :
    (cfCFAerialSwapVelocity31 i w).air 0 = (w (.inl (i,false)),w (.inl (i,true))) := by
  change speed w (Equiv.swap 0 i.succ 0) = _
  rw [Equiv.swap_apply_left]
  rfl

omit [LinearOrder K] in
theorem cfCFAerialSwapVelocity_pivot31 (i : Fin b) (w : Chart K b m) :
    (cfCFAerialSwapVelocity31 i w).air i.succ = 0 := by
  change speed w (Equiv.swap 0 i.succ i.succ) = _
  rw [Equiv.swap_apply_right]
  rfl

variable [IsStrictOrderedRing K]

theorem cfCFAerialSwapGauge_pivotPoint31 (i : Fin b) (x : OpenChart K b m) :
    aerial (cfNormalizeAffineRaw31 (cfCFAerialSwapConfig31 i x)) i.succ =
      (-x.val (.inl (i,false)) / x.val (.inl (i,true)), 1 / x.val (.inl (i,true))) := by
  rw [cfNormalizeAffineAerial31,cfCFAerialSwapConfig_pivot31,cfCFAerialSwapConfig_zero31]
  simp [cfAffinePointNormalize31]

theorem cfCFAerialSwapGauge_pivotVelocity31 (i : Fin b) (x : OpenChart K b m) (w : Chart K b m) :
    let u := x.val (.inl (i,false))
    let v := x.val (.inl (i,true))
    let du := w (.inl (i,false))
    let dv := w (.inl (i,true))
    speed (cfNormalizeRawVelocity31 (cfCFAerialSwapConfig31 i x) (cfCFAerialSwapVelocity31 i w)) i.succ =
      ((-du-dv*(-u/v))/v, (-(dv*(1/v)))/v) := by
  let U := cfCFAerialSwapConfig31 i x
  let W := cfCFAerialSwapVelocity31 i w
  let p := aerial (cfNormalizeAffineRaw31 U) i.succ
  change (((W.air i.succ).1-(W.air 0).1-(W.air 0).2*p.1)/(U.air 0).2,
    ((W.air i.succ).2-(W.air 0).2*p.2)/(U.air 0).2) = _
  have hp : p = (-x.val (.inl (i,false)) / x.val (.inl (i,true)), 1 / x.val (.inl (i,true))) :=
    cfCFAerialSwapGauge_pivotPoint31 i x
  have hu : U.air 0 = (x.val (.inl (i,false)),x.val (.inl (i,true))) := cfCFAerialSwapConfig_zero31 i x
  have hw : W.air 0 = (w (.inl (i,false)),w (.inl (i,true))) := cfCFAerialSwapVelocity_zero31 i w
  have hw0 : W.air i.succ = 0 := cfCFAerialSwapVelocity_pivot31 i w
  rw [hu,hw,hw0,hp]
  simp only [Prod.fst_zero,Prod.snd_zero,zero_sub]

#print axioms cfCFAerialSwapGauge_pivotPoint31
#print axioms cfCFAerialSwapGauge_pivotVelocity31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
