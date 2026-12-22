import HigherReconstruction.DiagonalBRTVFramedTaylorChain31
import HigherReconstruction.DiagonalBRTVComposeTaylorArrays31

/-! General non-strict A-infinity postcomposition reflects boundaries
on the same two dg endpoints. The supplied quasi condition is on the
decoded unary chain, not on the result of the composition. -/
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
  {a : List A → Letters k B}
  {X : Type x} {j : X → ℤ} {n : ℤ} {t : List X → Letters k A}
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 135000

theorem framedTaylorPost_cycle31 (ga : Graded g h a)
    (ca : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (q : LevelQuasi j g t r n) (v : Letters k X) (hv : v ∈ Fiber k j n) :
    unary (composeTaylorArrays31 a t) v ∈ Fiber k h n ∧
      unary s (unary (composeTaylorArrays31 a t) v) = 0 := by
  obtain ⟨hy,hd⟩ := q.toCycle v hv
  rw [composeTaylorArrays_unary31]
  refine ⟨literalTaylor_unary_fiber31 ga hy,?_⟩
  rw [← literalTaylor_unary_comm31 ca (unary t v),hd,map_zero]

theorem framedTaylorPost_reflect31 (ga : Graded g h a)
    (ca : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (hf : Quasi (U.framedTaylorChain31 V ga ca)) (q : LevelQuasi j g t r n)
    (v : Letters k X) (hv : v ∈ Fiber k j n)
    (b : Letters k B) (hb : b ∈ Fiber k h (n-1))
    (eq : unary (composeTaylorArrays31 a t) v = unary s b) : v = 0 := by
  let f := U.framedTaylorChain31 V ga ca
  obtain ⟨hz,hd⟩ := q.toCycle v hv
  let z := unary t v
  have hza : z ∈ Fiber k g ((n+1)-1) := by simpa only [add_sub_cancel_right] using hz
  let x := U.strictFrameDecode31 (n+1) z hza
  let y := V.strictFrameDecode31 n b hb
  have eX : U.code (n+1) x = z := U.strictFrameDecode_code31 (n+1) z hza
  have eY : V.code n y = b := V.strictFrameDecode_code31 n b hb
  have cx : D.c.d (n+1) x = 0 :=
    (U.strictFrameCode_d_zero_iff31 (n+1) x).mp (eX.symm ▸ hd)
  have fx : V.code (n+1) (f.app (n+1) x) = unary a z :=
    (U.framedTaylorDegree_code31 V ga (n+1) x).trans (congrArg (unary a) eX)
  have dy : E.c.d n y = f.app (n+1) x := by
    apply V.strictFrameCode_inj31 (n+1)
    rw [← V.diff_code,eY,fx]
    exact ((composeTaylorArrays_unary31 a t v).symm.trans eq).symm
  obtain ⟨c,hc⟩ := hf.detect n x cx ⟨y,dy⟩
  apply q.reflect v hv (U.code n c) (U.weights c)
  rw [U.diff_code,hc,eX]

#print axioms framedTaylorPost_cycle31
#print axioms framedTaylorPost_reflect31
end HigherReconstruction.Characteristic.Unfold.Presented
