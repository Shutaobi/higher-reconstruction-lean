import HigherReconstruction.DiagonalBRTVCWOmegaNativeConeRightInputs31
import HigherReconstruction.DiagonalBRTVCWOmegaRawPreDefectStage31

/-! The original degree−1 cone inclusion, reindexed as an ordinary raw
family A[1] -> Cone(f). Its only failure to be closed is the literal
shift of i f, with the original signs and endpoints. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31

open DiagonalTower (Chain)
open BoundedCoh (Homogeneous delta target target_eq castComponent shiftOne31 shiftOneMap31)
open BoundedCoh.NativeCone31 (cone sourceIn)
open OmegaRawPreFamily31 (RawFamily0 DefectPreEq31)
universe u
variable {R : Type u} [CommRing R]
variable {A B : BoundedCoh R}

def coneSourceInShifted31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    RawFamily0 (shiftOne31 A) (cone f hf) :=
  fun i => LinearMap.inr R (B.cochain.X i) (A.cochain.X (i+1))

private theorem sourceInShiftedIndex31 (i : ℤ) : i = target i (-1)+1 := by
  rw [target_eq]
  omega

theorem coneSourceInShifted_read31 (f : Homogeneous A B 0) (hf : delta 0 f = 0)
    (i : ℤ) (x : A.cochain.X i) :
    sourceIn f hf i x =
      coneSourceInShifted31 f hf (target i (-1)) (castComponent A (sourceInShiftedIndex31 i) x) := rfl

theorem coneSourceInShifted_defect31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) :
    DefectPreEq31 (coneSourceInShifted31 f hf)
      (shiftOneMap31 (Chain.comp (coneTargetInChain31 f hf) (coneMarkedArrowChain31 f hf))) := by
  intro i x
  let fx : B.cochain.X (i+1) := (coneMarkedArrowChain31 f hf).app (i+1) x
  apply Prod.ext
  · change B.cochain.d i (0 : B.cochain.X i) + fx - 0 = fx
    rw [map_zero, zero_add, sub_zero]
  · change -A.cochain.d (i+1) x - (-A.cochain.d (i+1) x) = 0
    exact sub_self _

theorem coneCast_snd31 (f : Homogeneous A B 0) (hf : delta 0 f = 0) {i j : ℤ} (e : i=j)
    (x : B.cochain.X i) (y : A.cochain.X (i+1)) :
    (castComponent (cone f hf) e (x,y)).2 =
      castComponent A (congrArg (fun n : ℤ => n+1) e) y := by
  cases e
  rfl

#print axioms coneSourceInShifted_read31
#print axioms coneSourceInShifted_defect31
#print axioms coneCast_snd31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaNativeConeInverse31
end
