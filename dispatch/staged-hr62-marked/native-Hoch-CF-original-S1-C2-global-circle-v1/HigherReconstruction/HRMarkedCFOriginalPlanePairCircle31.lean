import HigherReconstruction.HRMarkedCFOriginalPlaneUnitSlice31
import HigherReconstruction.HRMarkedCFInteriorCircleAxis31

/-! The genuine centred/unit representative of the full planar C₂ is
the full unit circle. This is not a local polar-coordinate patch.
Every proper directed internal pair reads exactly the positive angle
one-form against its angular tangent, including the reversed edge. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
open scoped Classical
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1430000

def cfOriginalPlanePairPoints31 (u : CFInteriorCircle31 K) : Fin 2 → K × K :=
  Fin.cases 0 (fun _ => u.val)

theorem cfOriginalPlanePairPoints_injective31 (u : CFInteriorCircle31 K) :
    Function.Injective (cfOriginalPlanePairPoints31 u) := by
  have hne : u.val ≠ 0 := by
    intro h
    have ht := u.property
    rw [h] at ht
    simp [radius] at ht
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact (hne h.symm).elim
  · exact (hne h).elim
  · rfl

def cfOriginalPlanePairUnitCircle31 :
    CFOriginalPlaneUnitSlice31 K (0 : Fin 2) 1 ≃ CFInteriorCircle31 K where
  toFun P := ⟨P.val.val 1,P.property.2⟩
  invFun u := ⟨⟨cfOriginalPlanePairPoints31 u,cfOriginalPlanePairPoints_injective31 u⟩,rfl,u.property⟩
  left_inv P := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    fin_cases i
    · exact P.property.1.symm
    · rfl
  right_inv u := Subtype.ext rfl

def cfOriginalPlanePairAngularVelocity31 (u : CFInteriorCircle31 K) : Fin 2 → K × K :=
  Fin.cases 0 (fun _ => (-u.val.2,u.val.1))

theorem cfOriginalPlanePairAngle_positive31 (u : CFInteriorCircle31 K) (i j : Fin 2) (h : i ≠ j) :
    let X := (cfOriginalPlanePairUnitCircle31 (K:=K)).symm u
    dArg (X.val.val j-X.val.val i)
      (cfOriginalPlanePairAngularVelocity31 u j-cfOriginalPlanePairAngularVelocity31 u i) = 1 := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · change dArg (u.val-0) ((-u.val.2,u.val.1)-0) = 1
    simpa only [sub_zero] using angular_unit u.val u.property
  · let v : K × K := (-u.val.2,u.val.1)
    change dArg (0-u.val) (0-v) = 1
    have hp : ((-1:K)*u.val.1,(-1:K)*u.val.2) = -u.val := by
      apply Prod.ext <;> simp
    have hv : ((-1:K)*v.1,(-1:K)*v.2) = -v := by
      apply Prod.ext <;> simp
    have hh := common_scale u.val v (t:=(-1:K)) (neg_ne_zero.mpr one_ne_zero)
    rw [hp,hv] at hh
    simpa only [zero_sub] using hh.trans (angular_unit u.val u.property)
  · exact (h rfl).elim

theorem cfOriginalPlanePairAngle_integral31 (I : (CFInteriorCircle31 K → K) → K) (τ : K)
    (hI : I 1 = τ) (i j : Fin 2) (h : i ≠ j) :
    I (fun u =>
      let X := (cfOriginalPlanePairUnitCircle31 (K:=K)).symm u
      dArg (X.val.val j-X.val.val i)
        (cfOriginalPlanePairAngularVelocity31 u j-cfOriginalPlanePairAngularVelocity31 u i)) = τ := by
  have e : (fun u : CFInteriorCircle31 K =>
      let X := (cfOriginalPlanePairUnitCircle31 (K:=K)).symm u
      dArg (X.val.val j-X.val.val i)
        (cfOriginalPlanePairAngularVelocity31 u j-cfOriginalPlanePairAngularVelocity31 u i)) = 1 :=
    funext fun u => cfOriginalPlanePairAngle_positive31 u i j h
  rw [e,hI]

#print axioms cfOriginalPlanePairUnitCircle31
#print axioms cfOriginalPlanePairAngle_positive31
#print axioms cfOriginalPlanePairAngle_integral31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star.InteriorFace
