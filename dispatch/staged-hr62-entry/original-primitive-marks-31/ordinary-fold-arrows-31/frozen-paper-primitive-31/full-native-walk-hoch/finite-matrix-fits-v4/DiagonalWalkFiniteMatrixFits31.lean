import HigherReconstruction.DiagonalWalkFiniteMatrixEvalGlyph31
import HigherReconstruction.DiagonalWalkFiniteMatrixDiagonalOps31

/-! The precise relation between ordinary matrix Hochschild cochains
and their values on native composable words. No assertion is made about
the values at other matrix words. This weaker relation is sufficient
and is stable under the signed differential. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z d : S} {r p q n : ℤ}
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 140000
local notation "B" => (Table.single (matrixAlgebra31 L))

structure MatrixFits31 (f : TermsAt L r) (F : TermsAt B r) : Prop where
  nil : ∀ {n : ℤ} (h : 0+r=n),
    F (n:=n) (.nil ()) h = matrixDiag31 L (fun x => f (n:=n) (.nil x) h)
  cons : ∀ {x y z : S} {p n : ℤ} (b : (L.hom y z).X p) (u : Walk L x y)
    (h : (Walk.cons b u).deg+r=n),
      F (n:=n) (matrixWalk31 (L:=L) (.cons b u)) (by rw [matrixWalk31_deg]; exact h) =
        matrixSlot31 L x z n (f (.cons b u) h)

theorem matrixExtend31_fits {f : TermsAt L r} (hf : Multilinear f) :
    MatrixFits31 f (matrixExtendTerms31 f) where
  nil h := matrixExtendTerms31_nil f h
  cons b u h := matrixExtend31_glyph_cons hf b u (by rw [matrixWalk31_deg]; exact h)

theorem glyphDegreeEq31 (a : Walk L x y) (h : a.deg+r=n) :
    (matrixWalk31 (L:=L) a).deg+r=n :=
  (congrArg (fun t : ℤ => t+r) (matrixWalk31_deg (L:=L) a)).trans h

theorem glyphSlotDegreeEq31 (v : Walk L y z) (u : Walk L x d)
    (h : v.deg+(p-1+u.deg)+r=n) :
    (matrixWalk31 (L:=L) v).deg+(p-1+(matrixWalk31 (L:=L) u).deg)+r=n :=
  (congrArg₂ (fun l t : ℤ => l+(p-1+t)+r) (matrixWalk31_deg (L:=L) v)
    (matrixWalk31_deg (L:=L) u)).trans h

namespace MatrixFits31

theorem append_cons_value {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (u : Walk L x d) (a : (L.hom d y).X p)
    (h : (v.append (.cons a u)).deg+r=n) :
    F (n:=n) (matrixWalk31 (L:=L) (v.append (.cons a u))) (glyphDegreeEq31 (v.append (.cons a u)) h) =
      matrixSlot31 L x z n (f (v.append (.cons a u)) h) := by
  cases v with
  | nil => exact H.cons a u h
  | cons b v => exact H.cons b (v.append (.cons a u)) h

theorem slot {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (u : Walk L x d) (a : (L.hom d y).X p) (h : v.deg+(p-1+u.deg)+r=n) :
    Slot (L:=B) F (matrixWalk31 (L:=L) v) (matrixWalk31 (L:=L) u) (n:=n) (glyphSlotDegreeEq31 v u h)
        (matrixSlot31 L d y p a) =
      matrixSlot31 L x z n (Slot (L:=L) f v u h a) := by
  have e : ((matrixWalk31 (L:=L) v).append (.cons (matrixSlot31 L d y p a) (matrixWalk31 (L:=L) u))) =
      matrixWalk31 (L:=L) (v.append (.cons a u)) := (matrixWalk31_append v (.cons a u)).symm
  have h' : (v.append (.cons a u)).deg+r=n := by rw [deg_append,deg_cons]; exact h
  calc
    _ = F (matrixWalk31 (L:=L) (v.append (.cons a u))) (glyphDegreeEq31 (v.append (.cons a u)) h') :=
      term_congr F e
    _ = _ := H.append_cons_value v u a h'

theorem mul_value_right {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (a : (L.hom y z).X p) (u : Walk L x y) (h : u.deg+r=q) (e : p+q=n) :
    matrixMul31 L e (matrixSlot31 L y z p a) (F (n:=q) (matrixWalk31 (L:=L) u) (glyphDegreeEq31 u h)) =
      matrixSlot31 L x z n (L.m e a (f u h)) := by
  cases u with
  | nil =>
      change matrixMul31 L e (matrixSlot31 L y z p a) (F (n:=q) (.nil ()) h) = _
      rw [H.nil h,matrixMul31_slot_diag]
  | cons b u =>
      rw [H.cons b u h,matrixMul31_slots]

theorem mul_value_left {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (a : (L.hom x y).X p) (h : v.deg+r=q) (e : q+p=n) :
    matrixMul31 L e (F (n:=q) (matrixWalk31 (L:=L) v) (glyphDegreeEq31 v h)) (matrixSlot31 L x y p a) =
      matrixSlot31 L x z n (L.m e (f v h) a) := by
  cases v with
  | nil =>
      change matrixMul31 L e (F (n:=q) (.nil ()) h) (matrixSlot31 L x y p a) = _
      rw [H.nil h,matrixMul31_diag_slot]
  | cons b v =>
      rw [H.cons b v h,matrixMul31_slots]
end MatrixFits31

#print axioms matrixExtend31_fits
#print axioms MatrixFits31.append_cons_value
#print axioms MatrixFits31.slot
#print axioms MatrixFits31.mul_value_right
#print axioms MatrixFits31.mul_value_left
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
