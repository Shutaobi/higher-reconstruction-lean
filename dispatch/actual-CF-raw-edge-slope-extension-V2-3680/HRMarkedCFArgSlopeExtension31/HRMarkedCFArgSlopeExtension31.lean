import HigherReconstruction.HRMarkedCFOriginalEdgeJet31

/-! The actual one-parameter CF argument derivative is the removable
difference quotient of the literal dArg value. Exact cleared
denominators on the common valid region use the same original jet. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
universe z
variable {K : Type z} [Field K]
set_option maxHeartbeats 1200000

def cfArgSlopeExtension31 (x v h : K × K) (t : K) : K :=
  (cfArgArea31 v h * radius x - cfArgArea31 x h * cfArgRadiusDirection31 x v -
    t * (cfArgArea31 x h * radius v)) / (radius (x+t • v) * radius x)

theorem cfArgSlopeExtension_zero31 (x v h : K × K) :
    cfArgSlopeExtension31 x v h 0 = cfArgFirstJet31 x v h := by
  simp only [cfArgSlopeExtension31,cfArgFirstJet31,zero_smul,add_zero,zero_mul,sub_zero,pow_two]

theorem cfArgSlopeExtension_original31 (x v h : K × K) {t : K} (ht : t ≠ 0)
    (hx : radius x ≠ 0) (hXt : radius (x+t • v) ≠ 0) :
    (dArg (x+t • v) h - dArg x h)/t = cfArgSlopeExtension31 x v h t := by
  change (cfArgArea31 (x+t • v) h / radius (x+t • v) - cfArgArea31 x h / radius x)/t = _
  rw [div_sub_div _ _ hXt hx,mul_comm (radius (x+t • v)) (cfArgArea31 x h),
    cfArg_clearedFirstJet31,cfArgSlopeExtension31]
  field_simp [ht,hx,hXt]
  ring

#print axioms cfArgSlopeExtension_zero31
#print axioms cfArgSlopeExtension_original31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle
