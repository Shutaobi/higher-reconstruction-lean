import HigherReconstruction.DiagonalWalkFiniteMatrixOuterFaces31

/-! The actual signed prefix scan and entire RHS on each composable
matrix word are the corresponding one native matrix entry. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {x y z : S} {r n : ℤ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
local notation "B" => (Table.single (matrixAlgebra31 L))

omit [Fintype S] [DecidableEq S] in
theorem rhs_nil31 (f : TermsAt L r) (h : 0+r+1=n) : rhs f (.nil x) h = 0 := by
  rw [rhs,front_nil,scan_nil,zero_add]

namespace MatrixFits31

theorem scan_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (u : Walk L x y) :
    ∀ {z : S} (v : Walk L y z) (h : v.deg+u.deg+r+1=n),
    scan (L:=B) (n:=n) F (matrixWalk31 (L:=L) v) (matrixWalk31 (L:=L) u) (by rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h) =
      matrixSlot31 L x z n (scan f v u h) := by
  induction u with
  | nil =>
      intro z v h
      change (0 : MatrixDegree31 L n) = matrixSlot31 L x z n 0
      exact (map_zero _).symm
  | @cons y t p a u ih =>
      intro z v h
      let v' := v.append (.cons a (.nil y))
      have h' : v'.deg+u.deg+r+1=n := by
        dsimp [v']
        rw [deg_append,deg_cons,deg_nil]
        rw [deg_cons] at h
        omega
      have eg : ((matrixWalk31 (L:=L) v).append (.cons (matrixSlot31 L y t p a) (.nil ()))) =
          matrixWalk31 (L:=L) v' := (matrixWalk31_append v (.cons a (.nil y))).symm
      have hB : (matrixWalk31 (L:=L) v).deg+(p-1+(matrixWalk31 (L:=L) u).deg)+r+1=n := by
        rw [matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h
      change scan F (matrixWalk31 (L:=L) v) (.cons (matrixSlot31 L y t p a) (matrixWalk31 (L:=L) u)) hB =
        matrixSlot31 L x z n (scan f v (.cons a u) h)
      rw [scan_cons,scan_cons]
      have hB' : ((matrixWalk31 (L:=L) v).append (.cons (matrixSlot31 L y t p a) (.nil ()))).deg +
          (matrixWalk31 (L:=L) u).deg+r+1=n := by rw [eg,matrixWalk31_deg (L:=L),matrixWalk31_deg (L:=L)]; exact h'
      have hh := (scan_congr F (matrixWalk31 (L:=L) u) (h:=hB') eg).trans (ih v' h')
      calc
        _ = (matrixSlot31 L x z n (inside f v a u h) +
              matrixSlot31 L x z n (following f v a u h)) + matrixSlot31 L x z n (scan f v' u h') :=
          congrArg₂ (·+·) (congrArg₂ (·+·) (H.inside_face v u a h) (H.following_face v u a h)) hh
        _ = _ := by rw [map_add,map_add]

theorem rhs_face {f : TermsAt L r} {F : TermsAt B r} (H : MatrixFits31 f F) (u : Walk L x y) (h : u.deg+r+1=n) :
    rhs (L:=B) (n:=n) F (matrixWalk31 (L:=L) u) (by rw [matrixWalk31_deg (L:=L)]; exact h) =
      matrixSlot31 L x y n (rhs f u h) := by
  have h₀ : (Walk.nil (L:=L) y).deg+u.deg+r+1=n := by rw [deg_nil,zero_add]; exact h
  unfold rhs
  calc
    _ = matrixSlot31 L x y n (front f u h) + matrixSlot31 L x y n (scan f (.nil y) u h₀) :=
      congrArg₂ (·+·) (H.front_face u h) (H.scan_face u (.nil y) h₀)
    _ = _ := (map_add _ _ _).symm
end MatrixFits31

#print axioms MatrixFits31.scan_face
#print axioms MatrixFits31.rhs_face
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
