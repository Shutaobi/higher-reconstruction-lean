import HigherReconstruction.DiagonalBRTVBoundedNativeCone31

/-! From a genuine primitive of the native cone inclusion, derive
the relative lifting equations by the original dg Leibniz and
the verified two native projection identities. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R] {X Y Z : BoundedCoh R}

private theorem relativeConeRegradeSame31 {n : ℤ} (h : n = n) (a : Homogeneous X Z n) :
    regrade h a = a := by
  funext i
  apply LinearMap.ext
  intro x
  rw [regrade_eval]
  rfl

private theorem relativeConeCompZeroLeft31 {p q : ℤ} (a : Homogeneous X Y p) :
    compose (0 : Homogeneous Y Z q) a = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval,Pi.zero_apply,LinearMap.zero_apply,map_zero]

private theorem relativeConeCompZeroRight31 {p q : ℤ} (a : Homogeneous Y Z q) :
    compose a (0 : Homogeneous X Y p) = 0 := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [compose_eval,Pi.zero_apply,LinearMap.zero_apply,map_zero]

variable {P A B : BoundedCoh R} (s : Homogeneous A B 0) (hs : delta 0 s = 0)
variable (v : Homogeneous P B 0)

theorem nativeConeRelativeLift_inclusion_closed31 (hv : delta 0 v = 0) :
    delta 0 (compose (NativeCone31.targetIn s hs) v) = 0 := by
  simpa only [relativeConeRegradeSame31,NativeCone31.targetIn_closed,hv,
    relativeConeCompZeroLeft31,relativeConeCompZeroRight31,smul_zero,add_zero] using
      delta_compose (NativeCone31.targetIn s hs) v

variable (H : Homogeneous P (NativeCone31.cone s hs) (-1))
variable (e : delta (-1) H = compose (NativeCone31.targetIn s hs) v)

include e in
theorem nativeConeRelativeLift_source_closed31 :
    delta 0 (compose (NativeCone31.sourceOut s hs) H) = 0 := by
  simpa only [relativeConeRegradeSame31,NativeCone31.sourceOut_closed,e,compose_assoc,
    NativeCone31.sourceOut_targetIn,relativeConeCompZeroLeft31,smul_zero,add_zero] using
      delta_compose (NativeCone31.sourceOut s hs) H

include e in
theorem nativeConeRelativeLift_target_boundary31 :
    delta (-1) (compose (NativeCone31.targetOut s hs) H) =
      v - compose s (compose (NativeCone31.sourceOut s hs) H) := by
  have hi : compose (NativeCone31.targetOut s hs) (compose (NativeCone31.targetIn s hs) v) = v := by
    rw [compose_assoc,relativeConeRegradeSame31,NativeCone31.targetOut_targetIn,
      comp_id_left,relativeConeRegradeSame31]
  have h0 : degreeSign R (0:ℤ) = 1 := by simp [degreeSign]
  have hD : delta (-1) (compose (NativeCone31.targetOut s hs) H) =
      compose (-compose s (NativeCone31.sourceOut s hs)) H + v := by
    simpa only [relativeConeRegradeSame31,NativeCone31.targetOut_delta,e,hi,h0,one_smul] using
      delta_compose (NativeCone31.targetOut s hs) H
  have hn : compose (-compose s (NativeCone31.sourceOut s hs)) H =
      -compose s (compose (NativeCone31.sourceOut s hs) H) := by
    have h := comp_smul_left (-1:R) (compose s (NativeCone31.sourceOut s hs)) H
    rw [neg_one_smul,neg_one_smul] at h
    rw [compose_assoc,relativeConeRegradeSame31]
    exact h
  rw [hD,hn]
  abel

#print axioms nativeConeRelativeLift_inclusion_closed31
#print axioms nativeConeRelativeLift_source_closed31
#print axioms nativeConeRelativeLift_target_boundary31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
