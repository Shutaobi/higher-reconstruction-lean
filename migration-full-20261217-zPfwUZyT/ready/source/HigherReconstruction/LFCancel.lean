import HigherReconstruction.LFSigns
import HigherReconstruction.LBCompose

/-! The two sign changes cancel along the very same graded path.
There is no analogous cancellation with just one signed end. -/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Anchor
open BarTriangular BarCoderivation BarVariation BarDesuspension HHBarMap COS
universe u
variable {k : Type u} [Field k] {X Y : Live k} (Q : Frame X) (R : Frame Y)
  (p : Zigzag X.val Y.val)
open Frame

theorem double_mark (a : Π₀ n : ℤ, COS.H X.val n) :
    (signH Y).symm ((DFinsupp.mapRange.linearEquiv p.equiv) (signH X a)) =
      (DFinsupp.mapRange.linearEquiv p.equiv) a := by
  rw [signH_inverse]
  apply DFinsupp.ext
  intro n
  change koszulSign k n • p.equiv n (koszulSign k n • a n) = p.equiv n (a n)
  rw [map_smul,sign_smul_involutive]

theorem same_mark :
    inFrames Q.conjugate R.conjugate p = inFrames Q R p := by
  apply LinearEquiv.ext
  intro a
  exact congrArg R.mark.symm (double_mark p (Q.mark a))

variable {Q R p}
def Typed.clean (t : Typed Q.conjugate R.conjugate p) : Typed Q R p := by
  have h : unary t.f = (inFrames Q R p).toLinearMap := by
    rw [← same_mark Q R p]
    exact t.first
  exact ⟨t.f,t.zero,t.strict,h,t.chain,t.proj,inverse_grade Q.wt R.wt _ _ h t.proj⟩

theorem Typed.clean_rows (t : Typed Q.conjugate R.conjugate p) : t.clean.f = t.f := rfl

#print axioms double_mark
#print axioms same_mark
#print axioms Typed.clean
#print axioms Typed.clean_rows
end HigherReconstruction.HHPrimitive.Anchor
end
