import HigherReconstruction.DiagonalBRTVNativeHeadRegrade31
import HigherReconstruction.DiagonalBRTVNativeBoundedShiftCompose31

/-! Part of the native finite-denominator argument: a degree-q perfect
head becomes an ordinary chain arrow after exactly the signed shift
A[-q]. Shifting back is the actual same head, also after postcomposing. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
universe u
variable {R : Type u} [CommRing R] {A B C : BoundedCoh R} {q : ℤ}

def nativeHeadAsDegreeZero31 (f : Homogeneous A B q) :
    Homogeneous (nativeShift31 A (-q)) B 0 :=
  regrade (neg_add_cancel q) (compose f (nativeShiftOut31 A (-q)))

theorem nativeHeadAsDegreeZero_closed31 (f : Homogeneous A B q) (hf : delta q f = 0) :
    delta 0 (nativeHeadAsDegreeZero31 f) = 0 := by
  unfold nativeHeadAsDegreeZero31
  rw [nativeHeadDelta_regrade31,delta_compose,hf,nativeShiftOut31_closed]
  simp only [nativeHeadCompose_zeroLeft31,nativeHeadCompose_zeroRight31,nativeHeadRegrade_zero31,
    smul_zero,add_zero]

theorem nativeHeadAsDegreeZero_restore31 (f : Homogeneous A B q) :
    regrade (show -(-q)+0=q by omega)
      (compose (nativeHeadAsDegreeZero31 f) (nativeShiftIn31 A (-q))) = f := by
  let o := nativeShiftOut31 A (-q)
  let i := nativeShiftIn31 A (-q)
  change regrade (show -(-q)+0=q by omega)
    (compose (regrade (neg_add_cancel q) (compose f o)) i) = f
  rw [nativeHeadRegrade_composeLeft31,nativeHeadRegrade_trans31]
  calc
    _ = regrade (show (-(-q)+(-q))+q=q by omega) (compose f (compose o i)) :=
      (nativeHeadRegrade_assoc31 f o i _ _).symm
    _ = regrade (zero_add q)
          (compose f (regrade (neg_add_cancel (-q)) (compose o i))) := by
      rw [nativeHeadRegrade_composeRight31,nativeHeadRegrade_trans31]
    _ = regrade (zero_add q) (compose f (idHom A)) :=
      congrArg (fun g => regrade (zero_add q) (compose f g)) (nativeShiftOut_after_In31 A (-q))
    _ = f := by
      rw [comp_id_right,nativeHeadRegrade_trans31,nativeHeadRegrade_self31]

theorem nativeHeadNormalizedPost_restore31 (s : Homogeneous B C 0) (f : Homogeneous A B q) :
    regrade (show -(-q)+(0+0)=q by omega)
      (compose (compose s (nativeHeadAsDegreeZero31 f)) (nativeShiftIn31 A (-q))) =
      regrade (add_zero q) (compose s f) := by
  let i := nativeShiftIn31 A (-q)
  let t := nativeHeadAsDegreeZero31 f
  calc
    _ = regrade (show (-(-q)+0)+0=q by omega) (compose s (compose t i)) :=
      (nativeHeadRegrade_assoc31 s t i _ _).symm
    _ = regrade (add_zero q)
          (compose s (regrade (show -(-q)+0=q by omega) (compose t i))) := by
      rw [nativeHeadRegrade_composeRight31,nativeHeadRegrade_trans31]
    _ = _ :=
      congrArg (fun g => regrade (add_zero q) (compose s g)) (nativeHeadAsDegreeZero_restore31 f)

#print axioms nativeHeadAsDegreeZero_closed31
#print axioms nativeHeadAsDegreeZero_restore31
#print axioms nativeHeadNormalizedPost_restore31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
