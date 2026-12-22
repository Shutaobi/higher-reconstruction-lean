import HigherReconstruction.PaperJoins.Sec051NativeCOSToWindows
import HigherReconstruction.PeifferFullBoth

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC
open HigherReconstruction.HHPrimitive HigherReconstruction.ActualMixedDescentPC
open Windows.OriginalMixedRawPC
universe u
variable {k Λ : Type u} [Field k] [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)

private abbrev XW : GoodDGCut.Model k W.Q := W.cutModel
private abbrev originalCycles (i : ℤ) := (XW W).rawZ i
private abbrev originalClass (i : ℤ) := (XW W).rawH i

def originalZero (a : Λ) : originalCycles W 0 :=
  (XW W).z₀.symm (W.fromWords.even a)

private abbrev nativeClassAt (i : ℤ) :=
  fullClass (k:=k) (R:=W.Q) (XW W) (Windows.signedInternal W) i

def fullZero (a : originalCycles W 0) := nativeClassAt W 0 a

private def negAt (q : originalClass W (-1)) :=
  W.words.fragment.identify (W.hMinusInWords q)

def wordNeg (z : originalCycles W (-1)) :=
  negAt W (rawQ (k:=k) (R:=W.Q) (XW W) (-1) z)

theorem wordNeg_onto : Function.Surjective (wordNeg W) :=
  W.words.fragment.identify.surjective.comp
    (W.hMinusInWords.surjective.comp (rawQ_surj (k:=k) (R:=W.Q) (XW W) (-1)))

private theorem full_wordNeg (z : originalCycles W (-1)) :
    fullHminus W (wordNeg W z) = nativeClassAt W (-1) z :=
  fullHminus_raw W (rawQ (k:=k) (R:=W.Q) (XW W) (-1) z)

theorem fullZero_mark (a : Λ) :
    fullH0 W (fullZero W (originalZero W a)) = W.words.fragment.q a := by
  let v := Windows.cycles (k:=k) (R:=W.Q) (XW W) (Windows.signedInternal W) 0 (originalZero W a)
  have hv : v.val = W.i a := rfl
  have e := fullClass_mk (k:=k) (R:=W.Q) (XW W) (Windows.signedInternal W) (originalZero W a)
  exact ((congrArg (fullH0 W) e).trans (fullH0_mk W v)).trans
    ((congrArg (aug W) hv).trans (aug_coeff W a))

theorem fullLeft_raw (a : originalCycles W 0) (z : originalCycles W (-1)) :
    cosLeft (full W) (fullZero W a) (fullHminus W (wordNeg W z)) =
      fullHminus W (wordNeg W (leftRaw (XW W) a z)) := by
  have h := fullClass_left (k:=k) (R:=W.Q) (XW W) (Windows.signedInternal W) a z
  exact ((congrArg (cosLeft (full W) (fullZero W a)) (full_wordNeg W z)).trans h).trans
    (full_wordNeg W (leftRaw (XW W) a z)).symm

theorem fullRight_raw (a : originalCycles W 0) (z : originalCycles W (-1)) :
    cosRight (full W) (fullZero W a) (fullHminus W (wordNeg W z)) =
      fullHminus W (wordNeg W (rightRaw (XW W) a z)) := by
  have h := fullClass_right (k:=k) (R:=W.Q) (XW W) (Windows.signedInternal W) a z
  exact ((congrArg (cosRight (full W) (fullZero W a)) (full_wordNeg W z)).trans h).trans
    (full_wordNeg W (rightRaw (XW W) a z)).symm

theorem markedLeft (a : Λ) (z : originalCycles W (-1)) :
    cosLeft (full W) ((fullH0 W).symm (W.words.fragment.q a)) (fullHminus W (wordNeg W z)) =
      fullHminus W (wordNeg W (leftRaw (XW W) (originalZero W a) z)) := by
  rw [← fullZero_mark W a, LinearEquiv.symm_apply_apply]
  exact fullLeft_raw W _ _

theorem markedRight (a : Λ) (z : originalCycles W (-1)) :
    cosRight (full W) ((fullH0 W).symm (W.words.fragment.q a)) (fullHminus W (wordNeg W z)) =
      fullHminus W (wordNeg W (rightRaw (XW W) (originalZero W a) z)) := by
  rw [← fullZero_mark W a, LinearEquiv.symm_apply_apply]
  exact fullRight_raw W _ _

#print axioms wordNeg_onto
#print axioms fullZero_mark
#print axioms markedLeft
#print axioms markedRight
end HigherReconstruction.PeifferBar.Adjoined.OriginalFullMixedPC


end
