import HigherReconstruction.DiagonalWalkFiniteMatrixInnerFaces31

/-! The two outer faces use the actual row/column evaluation on the
zero-arity diagonal and ordinary insertion on nonempty subwords. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z d : S} {r p n s : ℤ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000
local notation "B" => (Table.single (matrixAlgebra31 L))

omit [Fintype S] [DecidableEq S] in
theorem frontWithDegree31 (f : TermsAt L r) (b : (L.hom y z).X p) (u : Walk L x y)
    (h : (Walk.cons b u).deg+r+1=n) (g : u.deg+r=s) (e : p+s=n) :
    front f (.cons b u) h = twist (r*(p-1)) (L.m e b (f u g)) := by
  subst s
  rfl

omit [Fintype S] [DecidableEq S] in
theorem finalWithDegree31 (f : TermsAt L r) (v : Walk L y z) (a : (L.hom x y).X p)
    (h : v.deg+(p-1+0)+r+1=n) (g : v.deg+r=s) (e : s+p=n) :
    finalFace f v a h = -twist s (L.m e (f v g) a) := by
  subst s
  rfl

namespace MatrixFits31

theorem front_cons_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F)
    (b : (L.hom y z).X p) (u : Walk L x y) (h : (Walk.cons b u).deg+r+1=n) :
    front (L:=B) (n:=n) F (matrixWalk31 (L:=L) (.cons b u))
      (by rw [matrixWalk31_deg (L:=L)]; exact h) =
        matrixSlot31 L x z n (front f (.cons b u) h) := by
  let s := u.deg+r
  have e : p+s=n := by rw [deg_cons] at h; dsimp [s]; omega
  have g : (matrixWalk31 (L:=L) u).deg+r=s :=
    glyphDegreeEq31 u (rfl : u.deg+r=s)
  have hb : (Walk.cons (L:=B) (z:=()) (matrixSlot31 L y z p b)
      (matrixWalk31 (L:=L) u)).deg+r+1=n :=
    (congrArg (fun l : ℤ => p-1+l+r+1) (matrixWalk31_deg (L:=L) u)).trans h
  change front (L:=B) F (.cons (matrixSlot31 L y z p b) (matrixWalk31 (L:=L) u)) hb = _
  calc
    _ = twist (r*(p-1)) (matrixMul31 L e (matrixSlot31 L y z p b) (F (matrixWalk31 (L:=L) u) g)) :=
      frontWithDegree31 (L:=B) (z:=()) F (matrixSlot31 L y z p b)
        (matrixWalk31 (L:=L) u) hb g e
    _ = twist (r*(p-1)) (matrixSlot31 L x z n (L.m e b (f u rfl))) :=
      congrArg (twist (r*(p-1))) (H.mul_value_right b u rfl e)
    _ = _ := by rw [matrixTwist31_slot,frontWithDegree31 f b u h rfl e]

theorem front_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (u : Walk L x y) (h : u.deg+r+1=n) :
    front (L:=B) (n:=n) F (matrixWalk31 (L:=L) u) (by rw [matrixWalk31_deg (L:=L)]; exact h) =
      matrixSlot31 L x y n (front f u h) := by
  cases u with
  | nil =>
      change (0 : MatrixDegree31 L n) = matrixSlot31 L x x n 0
      exact (map_zero _).symm
  | cons b u => exact H.front_cons_face b u h

theorem final_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (a : (L.hom x y).X p) (h : v.deg+(p-1+0)+r+1=n) :
    finalFace (L:=B) (x:=()) (n:=n) F (matrixWalk31 (L:=L) v) (matrixSlot31 L x y p a) (by rw [matrixWalk31_deg (L:=L)]; exact h) =
      matrixSlot31 L x z n (finalFace f v a h) := by
  let s := v.deg+r
  have e : s+p=n := by dsimp [s]; omega
  have g : (matrixWalk31 (L:=L) v).deg+r=s := by rw [matrixWalk31_deg (L:=L)]
  have hb : (matrixWalk31 (L:=L) v).deg+(p-1+0)+r+1=n := by rw [matrixWalk31_deg (L:=L)]; exact h
  calc
    _ = -twist s (matrixMul31 L e (F (matrixWalk31 (L:=L) v) g) (matrixSlot31 L x y p a)) :=
      finalWithDegree31 (L:=B) (x:=()) F (matrixWalk31 (L:=L) v) (matrixSlot31 L x y p a) hb g e
    _ = -twist s (matrixSlot31 L x z n (L.m e (f v rfl) a)) :=
      congrArg (fun x => -twist s x) (H.mul_value_left v a rfl e)
    _ = _ := by rw [matrixTwist31_slot,finalWithDegree31 f v a h rfl e,map_neg]

theorem following_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (u : Walk L x d) (a : (L.hom d y).X p)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    following (L:=B) (n:=n) F (matrixWalk31 (L:=L) v) (matrixSlot31 L d y p a) (matrixWalk31 (L:=L) u)
          (by rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h) =
        matrixSlot31 L x z n (following f v a u h) := by
  cases u with
  | nil => exact H.final_face v a h
  | cons b u => exact H.collapse_face v u a b h
end MatrixFits31

#print axioms MatrixFits31.front_cons_face
#print axioms MatrixFits31.front_face
#print axioms MatrixFits31.final_face
#print axioms MatrixFits31.following_face
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
