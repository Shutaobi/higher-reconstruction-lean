import HigherReconstruction.DiagonalBRTVStrictPresentedFrameBoundary31
import HigherReconstruction.DiagonalBRTVLiteralTaylorUnaryChain31

/-! The first Taylor component of a general bar arrow is decoded using
the original two homogeneous dg frames. This applies to the actual
non-strict inverse in the published theorem. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  {a : List A → Letters k B}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000

theorem literalTaylor_unary_fiber31 (ga : Graded g h a) {n : ℤ}
    {x : Letters k A} (hx : x ∈ Fiber k g n) :
    unary a x ∈ Fiber k h n := by
  apply combination_mem
  intro i hi
  apply fiber_iff.mpr
  intro j hj
  simpa [degree,fiber_iff.mp hx i hi] using ga [i] (by simp) j hj

def framedTaylorDegree31 (ga : Graded g h a) (n : ℤ) : D.c.X n →ₗ[k] E.c.X n :=
  (V.frame n).toLinearMap.comp
    (((unary a).comp (U.code n)).codRestrict (Fiber k h (n-1))
      (fun x => literalTaylor_unary_fiber31 ga (U.weights x)))

theorem framedTaylorDegree_code31 (ga : Graded g h a) (n : ℤ) (x : D.c.X n) :
    V.code n (U.framedTaylorDegree31 V ga n x) = unary a (U.code n x) := by
  let z : Fiber k h (n-1) :=
    ⟨unary a (U.code n x),literalTaylor_unary_fiber31 ga (U.weights x)⟩
  change ((V.frame n).symm (V.frame n z)).val = z.val
  rw [LinearEquiv.symm_apply_apply]

def framedTaylorChain31 (ga : Graded g h a)
    (ca : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a)) :
    Chain D.c E.c where
  app := U.framedTaylorDegree31 V ga
  comm n x := by
    apply V.strictFrameCode_inj31 (n+1)
    rw [← V.diff_code,U.framedTaylorDegree_code31 V ga n x,
      U.framedTaylorDegree_code31 V ga (n+1) (D.c.d n x),← U.diff_code]
    exact (literalTaylor_unary_comm31 ca (U.code n x)).symm

#print axioms literalTaylor_unary_fiber31
#print axioms framedTaylorDegree_code31
#print axioms framedTaylorChain31
end HigherReconstruction.Characteristic.Unfold.Presented
