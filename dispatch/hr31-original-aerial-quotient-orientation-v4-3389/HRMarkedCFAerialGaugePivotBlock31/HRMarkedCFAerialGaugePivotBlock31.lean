import HigherReconstruction.HRMarkedCFAerialGaugeSwapOffPivot31
import HigherReconstruction.HRMarkedCFAerialGaugePivotSplit31

/-! The first two columns and first two rows of the actual gauge
transition, on the exact split of the two original pivot slots.
In the original fixed-i chart the changed coordinates are
(−u/v,1/v), so this 2-by-2 block has determinant (1/v)^3. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000

def cfCFAerialSwapPivotBlock31 (u v : K) : Matrix (Fin 2) (Fin 2) K :=
  !![-(1:K)/v,-(-u/v)/v; 0,-(1/v)/v]

theorem cfCFAerialSwapPivotBlock_det31 (u v : K) :
    (cfCFAerialSwapPivotBlock31 u v).det = (1/v)^3 := by
  rw [Matrix.det_fin_two]
  change (-(1:K)/v)*(-(1/v)/v) - (-(-u/v)/v)*0 = (1/v)^3
  simp only [mul_zero,sub_zero,div_eq_mul_inv,one_mul,neg_mul,neg_neg]
  ring

variable [LinearOrder K] [IsStrictOrderedRing K] {b m : ℕ}

def cfCFAerialSwapGaugeMatrix31 (i : Fin b) (x : OpenChart K b m) :
    Matrix (Slot b m) (Slot b m) K :=
  Matrix.of fun j k => cfCFAerialSwapGaugeDirection31 i x (Pi.single k 1) j

theorem cfCFAerialSwapGaugeMatrix_pivot31 (i : Fin b) (x : OpenChart K b m)
    (r c : Fin 2) :
    cfCFAerialSwapGaugeMatrix31 i x (cfCFAerialPivotSlot31 i r) (cfCFAerialPivotSlot31 i c) =
      cfCFAerialSwapPivotBlock31 (x.val (.inl (i,false))) (x.val (.inl (i,true))) r c := by
  let w : Chart K b m := Pi.single (cfCFAerialPivotSlot31 i c) (1:K)
  let u := x.val (.inl (i,false))
  let v := x.val (.inl (i,true))
  have eq := cfCFAerialSwapGauge_pivotVelocity31 i x w
  have eq₀ : cfCFAerialSwapGaugeDirection31 i x w (.inl (i,false)) =
      (-w (.inl (i,false))-w (.inl (i,true))*(-u/v))/v :=
    congrArg (fun y : K × K => y.1) eq
  have eq₁ : cfCFAerialSwapGaugeDirection31 i x w (.inl (i,true)) =
      (-(w (.inl (i,true))*(1/v)))/v :=
    congrArg (fun y : K × K => y.2) eq
  fin_cases r <;> fin_cases c
  · change cfCFAerialSwapGaugeDirection31 i x w (.inl (i,false)) = _
    rw [eq₀]
    norm_num [w,cfCFAerialPivotSlot31,cfCFAerialSwapPivotBlock31,Pi.single_apply]
    rfl
  · change cfCFAerialSwapGaugeDirection31 i x w (.inl (i,false)) = _
    rw [eq₀]
    norm_num [w,cfCFAerialPivotSlot31,cfCFAerialSwapPivotBlock31,Pi.single_apply,u]
    rfl
  · change cfCFAerialSwapGaugeDirection31 i x w (.inl (i,true)) = _
    rw [eq₁]
    norm_num [w,cfCFAerialPivotSlot31,cfCFAerialSwapPivotBlock31,Pi.single_apply]
  · change cfCFAerialSwapGaugeDirection31 i x w (.inl (i,true)) = _
    rw [eq₁]
    norm_num [w,cfCFAerialPivotSlot31,cfCFAerialSwapPivotBlock31,Pi.single_apply]
    rfl

#print axioms cfCFAerialSwapPivotBlock_det31
#print axioms cfCFAerialSwapGaugeMatrix_pivot31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
