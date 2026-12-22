import HigherReconstruction.PaperJoins.Sec051NativeCOSMixedBase
import HigherReconstruction.PeifferWindowRaw

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

namespace HigherReconstruction.PeifferBar.Windows.OriginalMixedRawPC
open HigherReconstruction.HHBarMap.DGSide HigherReconstruction.HHPrimitive
open HigherReconstruction.ActualMixedDescentPC
universe u
variable {k R : Type u} [Field k] [Ring R] [Algebra k R]
  (X : GoodDGCut.Model k R) (h : DirectSum.IsInternal X.gr.C)

def rawQ (i : ℤ) : X.rawZ i →ₗ[k] X.rawH i := (X.win.Bd i).mkQ

theorem rawQ_surj (i : ℤ) : Function.Surjective (rawQ X i) :=
  (X.win.Bd i).mkQ_surjective

def fullClass (i : ℤ) (z : X.rawZ i) : COS.H (dg X h) i :=
  (raw X h i) (rawQ X i z)

theorem fullClass_mk {i : ℤ} (z : X.rawZ i) :
    fullClass X h i z =
      (At.boundaries (k:=k) (X:=R) (dg X h).W (dg X h).d i).mkQ (cycles X h i z) :=
  raw_mk X h z

theorem fullClass_left (a : X.rawZ 0) (z : X.rawZ (-1)) :
    cosLeft (dg X h) (fullClass X h 0 a) (fullClass X h (-1) z) =
      fullClass X h (-1) (leftRaw X a z) := by
  simpa only [fullClass_mk] using
    (cosLeft_on_original (dg X h) (cycles X h 0 a) (cycles X h (-1) z)
      (cycles X h (-1) (leftRaw X a z)) (leftRaw_val X a z))

theorem fullClass_right (a : X.rawZ 0) (z : X.rawZ (-1)) :
    cosRight (dg X h) (fullClass X h 0 a) (fullClass X h (-1) z) =
      fullClass X h (-1) (rightRaw X a z) := by
  simpa only [fullClass_mk] using
    (cosRight_on_original (dg X h) (cycles X h 0 a) (cycles X h (-1) z)
      (cycles X h (-1) (rightRaw X a z)) (rightRaw_val X a z))

#print axioms fullClass_left
#print axioms fullClass_right
end HigherReconstruction.PeifferBar.Windows.OriginalMixedRawPC


end
