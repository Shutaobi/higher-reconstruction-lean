import HigherReconstruction.PaperJoins.Sec031ActualAllSideStrictCompletedFormOpsMap

/-! The genuine full-dimensional strict morphism of original completed
MC simplicial sets. It preserves curvature on the very same underlying
original R; no chosen preimage, abstract component map or inverse. -/
set_option autoImplicit false
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
open HigherReconstruction.HRForms
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.OddRoof.Taylor.Prism.IntervalQuotient
open scoped TensorProduct
variable {k I : Type} [Field k] [CharZero k] [DecidableEq I] [Fintype I]
variable {P : Palette k I} {j l : Side} {M : ℤ} {R : Module.End k (Arrays P)}
variable (D₀ : DRData P j l M R)
variable {n : ℕ}

def actualSideZeroArrow31 (x : (actualSideOps31 P j M).Zero n) :
    (actualSideOps31 P l M).Zero n :=
  fun a => actualSideFormMap31 D₀ (-(a:ℤ)+1) (piece k n a) (x a)

private theorem actualSideReadCut31 (s : Side)
    (x : (actualSideOps31 P s M).Zero n) (a m : ℕ) :
    ((actualSideOps31 P s M).read x a).val m =
      (piece k n a).subtype.lTensor (Trunc P s M (-(a:ℤ)+1) m) ((x a).val m) := rfl

private theorem actualSideArrowCut31 (x : (actualSideOps31 P j M).Zero n) (a m : ℕ) :
    ((actualSideZeroArrow31 D₀ x a).val m) =
      (strictNativeTrunc31 D₀ (-(a:ℤ)+1) m).rTensor (piece k n a) ((x a).val m) := rfl

theorem actualSide_read31 (x : (actualSideOps31 P j M).Zero n) (a : ℕ) :
    actualSideFormMap31 D₀ (-(a:ℤ)+1) (Forms k n) ((actualSideOps31 P j M).read x a) =
      (actualSideOps31 P l M).read (actualSideZeroArrow31 D₀ x) a := by
  apply Subtype.ext
  funext m
  rw [actualSideFormMap_at31,actualSideReadCut31,actualSideReadCut31,actualSideArrowCut31]
  rw [strictNative_forms_natural31 (V:=↥(piece k n a)) (W:=Forms k n)
    D₀ (-(a:ℤ)+1) m (piece k n a).subtype]

theorem actualSide_move31 {a b : ℤ} (h : a=b)
    (x : (actualSideOps31 P j M).Gr a n) :
    actualSideFormMap31 D₀ b (Forms k n) ((actualSideOps31 P j M).move h x) =
      (actualSideOps31 P l M).move h (actualSideFormMap31 D₀ a (Forms k n) x) := by
  subst b
  rfl

theorem actualSide_horizontal31 (x : (actualSideOps31 P j M).Zero n) (f : ℕ) :
    actualSideFormMap31 D₀ (-(f:ℤ)+1+1) (Forms k n) ((actualSideOps31 P j M).horizontal x f) =
      (actualSideOps31 P l M).horizontal (actualSideZeroArrow31 D₀ x) f := by
  apply Subtype.ext
  funext m
  rw [actualSideFormMap_at31,Ops.horizontal,Ops.horizontal,Chain.horizontal_at,Chain.horizontal_at,
    ← actualSide_read31,actualSideFormMap_at31]
  exact actualSide_dTensor31 D₀ (-(f:ℤ)+1) m (((actualSideOps31 P j M).read x f).val m)

set_option maxHeartbeats 900000 in
theorem actualSide_vertical31 (x : (actualSideOps31 P j M).Zero n) (f : ℕ) :
    actualSideFormMap31 D₀ (-(f:ℤ)+1+1) (Forms k n) ((actualSideOps31 P j M).vertical x f) =
      (actualSideOps31 P l M).vertical (actualSideZeroArrow31 D₀ x) f := by
  cases f with
  | zero => simp only [Ops.vertical,map_zero]
  | succ a =>
    rw [Ops.vertical,Ops.vertical,actualSide_move31,Chain.verticalPart,Chain.verticalPart,
      LinearMap.smul_apply,LinearMap.smul_apply,map_smul]
    have h := actualSideFormMap_change31 D₀ (-(a:ℤ)+1) (HRForms.d k n)
      ((actualSideOps31 P j M).read x a)
    rw [actualSide_read31] at h
    exact congrArg (fun z : (actualSideOps31 P l M).Gr (-(a:ℤ)+1) n =>
      ((actualSideOps31 P l M).move
        (show -(a:ℤ)+1 = -((a+1:ℕ):ℤ)+1+1 by omega))
          (Weight.χ k (-(a:ℤ)) • z)) h

theorem actualSide_term31 (x : (actualSideOps31 P j M).Zero n) (f : ℕ) (i : Fin (f+1)) :
    actualSideFormMap31 D₀ (-(f:ℤ)+1+1) (Forms k n) ((actualSideOps31 P j M).term x f i) =
      (actualSideOps31 P l M).term (actualSideZeroArrow31 D₀ x) f i := by
  rw [Ops.term,Ops.term,actualSide_move31,actualSidePair_map31]
  rfl

theorem actualSide_curv31 (x : (actualSideOps31 P j M).Zero n) (f : ℕ) :
    actualSideFormMap31 D₀ (-(f:ℤ)+1+1) (Forms k n) ((actualSideOps31 P j M).curv x f) =
      (actualSideOps31 P l M).curv (actualSideZeroArrow31 D₀ x) f := by
  simp only [Ops.curv,map_add,map_smul,map_sum,actualSide_horizontal31,actualSide_vertical31,actualSide_term31]

private theorem actualSideRestrictCut31 (s : Side) {m : ℕ}
    (u : DR.Simplicial.Delta n m) (x : (actualSideOps31 P s M).Zero m) (a r : ℕ) :
    (((actualSideOps31 P s M).restrict u x) a).val r =
      (pullPiece k u a).lTensor (Trunc P s M (-(a:ℤ)+1) r) ((x a).val r) := rfl

theorem actualSideZero_natural31 {m : ℕ} (u : DR.Simplicial.Delta n m)
    (x : (actualSideOps31 P j M).Zero m) :
    (actualSideOps31 P l M).restrict u (actualSideZeroArrow31 D₀ x) =
      actualSideZeroArrow31 D₀ ((actualSideOps31 P j M).restrict u x) := by
  funext a
  apply Subtype.ext
  funext r
  rw [actualSideRestrictCut31,actualSideArrowCut31,actualSideArrowCut31,actualSideRestrictCut31]
  rw [strictNative_forms_natural31 (V:=↥(piece k m a)) (W:=↥(piece k n a))
    D₀ (-(a:ℤ)+1) r (pullPiece k u a)]

def actualSideStrictMCMap31 :
    DR.Simplicial.Map (actualSideMC31 P j M) (actualSideMC31 P l M) where
  app _ x := ⟨actualSideZeroArrow31 D₀ x.val,by
    intro f
    rw [← actualSide_curv31,x.property f,map_zero]⟩
  natural u x := Subtype.ext (actualSideZero_natural31 D₀ u x.val)

#print axioms actualSideZeroArrow31
#print axioms actualSide_curv31
#print axioms actualSideZero_natural31
#print axioms actualSideStrictMCMap31
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Simplex
end
