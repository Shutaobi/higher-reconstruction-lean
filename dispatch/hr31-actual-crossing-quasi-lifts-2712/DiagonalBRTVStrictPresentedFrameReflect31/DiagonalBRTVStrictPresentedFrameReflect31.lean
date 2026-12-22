import HigherReconstruction.DiagonalBRTVStrictPresentedFrameBoundary31
import HigherReconstruction.DiagonalBRTVStrictPresentedTaylorGrade31

/-! A boundary in the postcomposed displayed frame is detected by the
actual strict dg quasi-isomorphism, with its original cycle and inverse
frame. No arbitrary H comparison or inverse chain map is assumed. -/
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Presented
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open HigherReconstruction.DiagonalTower
universe u v w w' x
variable {k : Type u} [Field k]
  {D E : DiagonalDGA.Algebra.{u,v} k}
  {A : Type w} {B : Type w'} {g : A → ℤ} {h : B → ℤ}
  {r : List A → Letters k A} {s : List B → Letters k B}
  (U : Presented D g r) (V : Presented E h s)
  (f : DiagonalDGA.Morphism (RingHom.id k) D E)
  {X : Type x} {j : X → ℤ} {n : ℤ} {a : List X → Letters k A}
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 125000

theorem strictFramePost_cycle31 (q : LevelQuasi j g a r n)
    (v : Letters k X) (hv : v ∈ Fiber k j n) :
    unary (fun z => U.strictFrameLetters31 V f (a z)) v ∈ Fiber k h n ∧
      unary s (unary (fun z => U.strictFrameLetters31 V f (a z)) v) = 0 := by
  obtain ⟨hy,hd⟩ := q.toCycle v hv
  rw [U.strictFramePost_unary31 V f]
  refine ⟨U.strictFrameLetters_gradedFiber31 V f n (unary a v) hy,?_⟩
  have hm : unary a v ∈ Fiber k g ((n+1)-1) := by simpa only [add_sub_cancel_right] using hy
  rw [U.strictFrameLetters_commFiber31 V f (n+1) (unary a v) hm,hd,map_zero]

theorem strictFramePost_reflect31 (hf : Quasi f.f) (q : LevelQuasi j g a r n)
    (v : Letters k X) (hv : v ∈ Fiber k j n)
    (b : Letters k B) (hb : b ∈ Fiber k h (n-1))
    (eq : unary (fun z => U.strictFrameLetters31 V f (a z)) v = unary s b) :
    v = 0 := by
  obtain ⟨hz,hd⟩ := q.toCycle v hv
  let z := unary a v
  have hza : z ∈ Fiber k g ((n+1)-1) := by simpa only [add_sub_cancel_right] using hz
  let x := U.strictFrameDecode31 (n+1) z hza
  let y := V.strictFrameDecode31 n b hb
  have eX : U.code (n+1) x = z := U.strictFrameDecode_code31 (n+1) z hza
  have eY : V.code n y = b := V.strictFrameDecode_code31 n b hb
  have cx : D.c.d (n+1) x = 0 :=
    (U.strictFrameCode_d_zero_iff31 (n+1) x).mp (eX.symm ▸ hd)
  have dy : E.c.d n y = f.f.app (n+1) x := by
    apply V.strictFrameCode_inj31 (n+1)
    rw [← V.diff_code,eY,← U.strictFrameLetters_onCode31 V f (n+1) x,eX]
    exact ((U.strictFramePost_unary31 V f a v).symm.trans eq).symm
  obtain ⟨c,hc⟩ := hf.detect n x cx ⟨y,dy⟩
  apply q.reflect v hv (U.code n c) (U.weights c)
  rw [U.diff_code,hc,eX]

#print axioms strictFramePost_cycle31
#print axioms strictFramePost_reflect31
end HigherReconstruction.Characteristic.Unfold.Presented
