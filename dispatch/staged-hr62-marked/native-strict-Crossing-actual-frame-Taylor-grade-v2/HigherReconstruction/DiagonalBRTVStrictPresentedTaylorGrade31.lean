import HigherReconstruction.DiagonalBRTVStrictPresentedFrameLetters31
import HigherReconstruction.HHBarCharHExtUnaryConjugate

/-! The actual framed dg map is a degree-zero strict Taylor map, so
neither extra Taylor components nor a nonzero nullary term appear. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.Characteristic.K.HExt.Unary
universe u v w w'
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 105000

theorem strictFrameLetters_gradedFiber31 (n : ℤ) (x : Letters k A)
    (hx : x ∈ Fiber k g n) :
    U.strictFrameLetters31 V f x ∈ Fiber k h n := by
  let a : Fiber k g (n+1-1) := ⟨x,by simpa only [add_sub_cancel_right] using hx⟩
  have e := U.strictFrameLetters_onFiber31 V f (n+1) a
  have p : (U.strictFrameDegree31 V f (n+1) a).val ∈ Fiber k h n :=
    by simpa only [add_sub_cancel_right] using (U.strictFrameDegree31 V f (n+1) a).property
  exact e.symm ▸ p

theorem strictFrameTaylor_grade31 :
    Graded g h (Taylor.strict (U.strictFrameLetters31 V f)) :=
  Taylor.strict_graded _ (fun i j hj =>
    fiber_iff.mp (U.strictFrameLetters_gradedFiber31 V f (g i) (Finsupp.single i 1)
      (Finsupp.single_mem_supported k _ rfl)) j hj)

#print axioms strictFrameLetters_gradedFiber31
#print axioms strictFrameTaylor_grade31
end HigherReconstruction.Characteristic.Unfold.Presented
