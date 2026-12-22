import HigherReconstruction.DiagonalBRTVStrictPresentedFrameBoundary31

/-! The actual strict quasi-isomorphism lifts each target cycle. The
boundary left by the original Taylor map is pushed across the same
dg arrow before subtracting the lifted boundary. -/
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
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 130000

theorem strictFramePost_onto31 (hf : Quasi f.f) (q : LevelQuasi j g a r n)
    (y : Letters k B) (hy : y ∈ Fiber k h n) (cy : unary s y = 0) :
    ∃ v ∈ Fiber k j n, ∃ c ∈ Fiber k h (n-1),
      unary (fun z => U.strictFrameLetters31 V f (a z)) v = y + unary s c := by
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
  let c := V.code n (f.f.app n z - e)
  refine ⟨v,hv,c,V.weights _,?_⟩
  have actual :
      V.code (n+1) (f.f.app (n+1) d) + V.code (n+1) (E.c.d n e) = y :=
    ((V.code (n+1)).map_add (f.f.app (n+1) d) (E.c.d n e)).symm.trans
      ((congrArg (V.code (n+1)) he).trans wy)
  have bd :
      U.strictFrameLetters31 V f (unary r b) =
        V.code (n+1) (E.c.d n (f.f.app n z)) := by
    rw [← U.strictFrameLetters_commFiber31 V f n b hb,← ze,
      U.strictFrameLetters_onCode31 V f n z,V.diff_code]
  have cc : unary s c =
      V.code (n+1) (E.c.d n (f.f.app n z)) - V.code (n+1) (E.c.d n e) := by
    simp only [c,V.diff_code,map_sub]
  rw [U.strictFramePost_unary31 V f,ev,map_add,U.strictFrameLetters_onCode31 V f,bd,cc,← actual]
  abel

#print axioms strictFramePost_onto31
end HigherReconstruction.Characteristic.Unfold.Presented
