import HigherReconstruction.DiagonalWalkFiniteMatrixFits31
import HigherReconstruction.DiagonalWalkRecursion

/-! The actual native unary and binary faces are respected on the
specified composable matrix words, with the same suspended signs. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
open DiagonalWeights
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z d t : S} {r p q n : ℤ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 145000
local notation "B" => (Table.single (matrixAlgebra31 L))

namespace MatrixFits31

theorem inside_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (u : Walk L x d) (a : (L.hom d y).X p)
    (h : v.deg+(p-1+u.deg)+r+1=n) :
    inside (L:=B) (n:=n) F (matrixWalk31 (L:=L) v) (matrixSlot31 L d y p a) (matrixWalk31 (L:=L) u)
      (by rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h) =
        matrixSlot31 L x z n (inside f v a u h) := by
  have he : v.deg+(p+1-1+u.deg)+r=n := by omega
  have hB : (matrixWalk31 (L:=L) v).deg+(p+1-1+(matrixWalk31 (L:=L) u).deg)+r=n := by
    rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact he
  calc
    _ = -twist (v.deg+r) (Slot (L:=B) F (matrixWalk31 (L:=L) v) (matrixWalk31 (L:=L) u) hB
        (matrixD31 L p (matrixSlot31 L d y p a))) := by
      unfold inside
      exact congrArg (fun s : ℤ => -twist (s+r) (Slot (L:=B) F (matrixWalk31 (L:=L) v)
        (matrixWalk31 (L:=L) u) hB (matrixD31 L p (matrixSlot31 L d y p a)))) (matrixWalk31_deg (L:=L) v)
    _ = -twist (v.deg+r) (matrixSlot31 L x z n (Slot f v u he ((L.hom d y).d p a))) := by
      rw [matrixSlot31_d, H.slot v u ((L.hom d y).d p a) he]
    _ = _ := by rw [matrixTwist31_slot,inside,map_neg]

theorem collapse_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (v : Walk L y z) (u : Walk L x t) (a : (L.hom d y).X p)
    (b : (L.hom t d).X q) (h : v.deg+(p-1+(q-1+u.deg))+r+1=n) :
    collapse (L:=B) (d:=()) (n:=n) F (matrixWalk31 (L:=L) v) (matrixSlot31 L d y p a) (matrixSlot31 L t d q b) (matrixWalk31 (L:=L) u)
      (by rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h) =
        matrixSlot31 L x z n (collapse f v a b u h) := by
  have he : v.deg+(p+q-1+u.deg)+r=n := by omega
  have hB : (matrixWalk31 (L:=L) v).deg+(p+q-1+(matrixWalk31 (L:=L) u).deg)+r=n := by
    rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact he
  calc
    _ = twist (v.deg+r+(p-1)) (Slot (L:=B) F (matrixWalk31 (L:=L) v) (matrixWalk31 (L:=L) u) hB
        (matrixMul31 L rfl (matrixSlot31 L d y p a) (matrixSlot31 L t d q b))) := by
      unfold collapse
      exact congrArg (fun s : ℤ => twist (s+r+(p-1)) (Slot (L:=B) F (matrixWalk31 (L:=L) v)
        (matrixWalk31 (L:=L) u) hB (matrixMul31 L rfl (matrixSlot31 L d y p a)
          (matrixSlot31 L t d q b)))) (matrixWalk31_deg (L:=L) v)
    _ = twist (v.deg+r+(p-1)) (matrixSlot31 L x z n (Slot f v u he (L.m rfl a b))) := by
      rw [matrixMul31_slots,H.slot v u (L.m rfl a b) he]
    _ = _ := by rw [matrixTwist31_slot,collapse]
end MatrixFits31

#print axioms MatrixFits31.inside_face
#print axioms MatrixFits31.collapse_face
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
