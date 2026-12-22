import HigherReconstruction.DiagonalBRTVFramedTaylorChain31
import HigherReconstruction.DiagonalBRTVComposeTaylorArrays31

/-! Surjectivity on class representatives for same-arrow non-strict
postcomposition. The correction is the pushforward of the source
boundary minus the actual lifting boundary in the target. -/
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
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 145000

theorem framedTaylorPost_onto31 (ga : Graded g h a)
    (ca : (expand a).comp (insertionBar g r) = (insertionBar h s).comp (expand a))
    (hf : Quasi (U.framedTaylorChain31 V ga ca)) (q : LevelQuasi j g t r n)
    (y : Letters k B) (hy : y ∈ Fiber k h n) (cy : unary s y = 0) :
    ∃ v ∈ Fiber k j n, ∃ c ∈ Fiber k h (n-1),
      unary (composeTaylorArrays31 a t) v = y + unary s c := by
  let f := U.framedTaylorChain31 V ga ca
  have hy' : y ∈ Fiber k h ((n+1)-1) := by simpa only [add_sub_cancel_right] using hy
  let w := V.strictFrameDecode31 (n+1) y hy'
  have wy : V.code (n+1) w = y := V.strictFrameDecode_code31 (n+1) y hy'
  have cw : E.c.d (n+1) w = 0 :=
    (V.strictFrameCode_d_zero_iff31 (n+1) w).mp (by rw [wy]; exact cy)
  obtain ⟨d,cd,e,he⟩ := hf.lift n w cw
  have hd : U.code (n+1) d ∈ Fiber k g n := by
    simpa only [add_sub_cancel_right] using U.weights d
  have dz : unary r (U.code (n+1) d) = 0 :=
    (U.strictFrameCode_d_zero_iff31 (n+1) d).mpr cd
  obtain ⟨v,hv,b,hb,ev⟩ := q.onto _ hd dz
  let z := U.strictFrameDecode31 n b hb
  have ze : U.code n z = b := U.strictFrameDecode_code31 n b hb
  let c := V.code n (f.app n z - e)
  refine ⟨v,hv,c,V.weights _,?_⟩
  have actual :
      V.code (n+1) (f.app (n+1) d) + V.code (n+1) (E.c.d n e) = y :=
    ((V.code (n+1)).map_add (f.app (n+1) d) (E.c.d n e)).symm.trans
      ((congrArg (V.code (n+1)) he).trans wy)
  have bd : unary a (unary r b) = V.code (n+1) (E.c.d n (f.app n z)) := by
    rw [literalTaylor_unary_comm31 ca b,← ze,← U.framedTaylorDegree_code31 V ga n z]
    exact V.diff_code (f.app n z)
  have cc : unary s c =
      V.code (n+1) (E.c.d n (f.app n z)) - V.code (n+1) (E.c.d n e) := by
    simp only [c,V.diff_code,map_sub]
  have atd : unary a (U.code (n+1) d) = V.code (n+1) (f.app (n+1) d) :=
    (U.framedTaylorDegree_code31 V ga (n+1) d).symm
  rw [composeTaylorArrays_unary31,ev,map_add,atd,bd,cc,← actual]
  abel

#print axioms framedTaylorPost_onto31
end HigherReconstruction.Characteristic.Unfold.Presented
