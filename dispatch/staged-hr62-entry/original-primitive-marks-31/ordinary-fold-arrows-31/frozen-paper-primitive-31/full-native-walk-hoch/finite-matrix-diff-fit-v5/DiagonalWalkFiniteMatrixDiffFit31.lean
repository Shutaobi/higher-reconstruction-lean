import HigherReconstruction.DiagonalWalkFiniteMatrixScan31
import HigherReconstruction.DiagonalWalkRawDiff31

/-! The genuine matrix-word readback relation is stable under the
actual signed differential, even when the matrix cochain is not chosen
by extension. This allows composing two differential readbacks. -/

noncomputable section
namespace HigherReconstruction.PointRecovery.Morita.Table.Walk
universe u v w
variable {k : Type u} [Field k] {S : Type w} [Fintype S] [DecidableEq S]
variable {L : Table.{u,v,w} k S}
variable {r n : ℤ}
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000
local notation "B" => (Table.single (matrixAlgebra31 L))

namespace MatrixFits31

theorem rawDiff {f : RawTerms31 L r} {F : RawTerms31 B r}
    (H : MatrixFits31 (rawCoeff31 f) (rawCoeff31 F)) : MatrixFits31 (rawCoeff31 (rawDiff31 L r f)) (rawCoeff31 (rawDiff31 B r F)) := by
  constructor
  · intro n h
    have e : r+1=n := by omega
    cases e
    have qM : (Walk.nil (L:=B) ()).deg+r=r := zero_add r
    have hh (a : S) : rawCoeff31 (rawDiff31 L r f) (.nil a) h =
        (L.hom a a).d r (rawCoeff31 f (.nil a) (zero_add r)) := by
      rw [rawDiff31_read (.nil a) (zero_add r) f,rhs_nil31,sub_zero]
    calc
      _ = matrixD31 L r (rawCoeff31 F (.nil ()) qM) -
          (show MatrixDegree31 L (r+1) from
            rhs (L:=B) (n:=r+1) (rawCoeff31 F) (.nil ()) (congrArg (·+1) qM)) :=
        rawDiff31_read (.nil ()) qM F
      _ = matrixDiag31 L (fun a => (L.hom a a).d r (rawCoeff31 f (.nil a) (zero_add r))) := by
        rw [rhs_nil31,sub_zero,H.nil qM,matrixD31_diag]
      _ = _ := congrArg (matrixDiag31 L) (funext hh).symm
  · intro x y z p n b u h
    let w := Walk.cons b u
    let s := w.deg+r
    have hn : w.deg+(r+1)=n := h
    have e : s+1=n := (add_assoc w.deg r 1).trans hn
    cases e
    have g : (matrixWalk31 (L:=L) w).deg+r=s := by rw [matrixWalk31_deg (L:=L)]
    calc
      _ = matrixD31 L s (rawCoeff31 F (matrixWalk31 (L:=L) w) g) -
          (show MatrixDegree31 L (s+1) from
            rhs (L:=B) (n:=s+1) (rawCoeff31 F) (matrixWalk31 (L:=L) w) (congrArg (·+1) g)) :=
        rawDiff31_read (matrixWalk31 (L:=L) w) g F
      _ = matrixSlot31 L x z (s+1) ((L.hom x z).d s (rawCoeff31 f w rfl)) -
          matrixSlot31 L x z (s+1) (rhs (rawCoeff31 f) w rfl) := by
        rw [show rawCoeff31 F (matrixWalk31 (L:=L) w) g = matrixSlot31 L x z s (rawCoeff31 f w rfl)
          from H.cons b u rfl, matrixSlot31_d, H.rhs_face w rfl]
      _ = _ := by
        rw [← map_sub]
        exact congrArg (matrixSlot31 L x z (s+1)) (rawDiff31_read w rfl f).symm
end MatrixFits31

#print axioms MatrixFits31.rawDiff
end HigherReconstruction.PointRecovery.Morita.Table.Walk
end
