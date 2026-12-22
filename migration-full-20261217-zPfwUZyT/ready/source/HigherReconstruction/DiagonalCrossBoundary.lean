import HigherReconstruction.DiagonalCrossHom

/-!
# The crossing homotopy and twisted coevaluation
No relative lift and no derived Morita theorem are needed for this step.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 800000

namespace Crossing
variable {D : RawDG k g} {W : Prism.Odd D} {E : StrictUnit D} {t : k}
namespace Single
variable {z : D.bar.cycles (-1)} (c : Single W t z)

theorem raw_cell (a : L k A) (v : V k A) (b : L k A) :
    D.d (hom D c.F (letter a * v * letter b)) =
      hom D c.F (D.b (letter a * v * letter b)) + coeval z (letter a * v * letter b)
      - t • (D.mul W.x (hom D c.F (letter a * v * letter b)) +
        hom D c.F (left D W.x (letter a * v * letter b))) := by
  rw [hom_last,leibniz,c.cocycle,theta_odd,b_last,map_add (hom D c.F),map_sub (hom D c.F),hom_last,hom_last,
    c.hom_tail,c.parity_F,coeval,eval_cell,neg_add_cancel,theta_zero,
    left_last,map_mul (counit k A),counit_letter,zero_mul,zero_smul,add_zero,hom_last]
  simp only [map_sub,map_add,map_smul,LinearMap.sub_apply,LinearMap.add_apply,
    LinearMap.smul_apply,D.assoc,map_neg]
  abel

theorem raw (v : V k A) (h : v ∈ AtLeast k A 2) :
    D.d (hom D c.F v) =
      hom D c.F (D.b v) + coeval z v - t •
        (D.mul W.x (hom D c.F v) + hom D c.F (left D W.x v)) := by
  apply on_cells (P:=fun w => D.d (hom D c.F w) =
    hom D c.F (D.b w) + coeval z w - t •
      (D.mul W.x (hom D c.F w) + hom D c.F (left D W.x w))) v h
  · simp
  · intro m n i j; simp only [map_add,i,j,smul_add];abel
  · intro r m i; simp only [map_smul,i,smul_add,smul_sub];rw [smul_comm r t,smul_comm r t]
  · exact c.raw_cell

theorem projection (v : V k A) :
    hom D c.F (D.b v) = -(D.mul (c.F 1) (aug D v)) - hom D c.F (bd D v) := by
  have r : hom D c.F (letter (D.project v)) = -(D.mul (c.F 1) (aug D v)) := by
    rw [← one_mul (letter _),hom_last,aug,LinearMap.neg_apply,LinearMap.comp_apply,map_neg,neg_neg]
  rw [bd_apply,map_sub,r,sub_sub_cancel]

theorem endpoint (v : V k A) :
    hom D c.F (right D W.x v) = -(D.mul (hom D c.F v) W.x) := by
  induction v using by_last with
  | zero => simp
  | add u v i j =>
    rw [map_add,map_add,i,j,map_add,map_add,LinearMap.add_apply,neg_add]
  | smul s v i =>
    rw [map_smul,map_smul,i,map_smul,map_smul,LinearMap.smul_apply,smul_neg]
  | empty => rw [right_one,map_zero,hom,last_one,map_zero,LinearMap.zero_apply,neg_zero]
  | snoc w b =>
    rw [right_apply,hom_last,theta_mul,theta_grade 1 W.grade,zero_add,one_mul,sign_one,
      neg_one_smul,map_neg,map_neg,hom_last,D.assoc]

theorem compare (J : Gauge.Lift W E t) :
    D.d (hom D c.F J.v) = coeval z J.v - c.F 1 := by
  have h : θ g 1 (hom D c.F J.v) = -(hom D c.F J.v) := by
    rw [theta_grade 1 (c.grade_hom J.grade.2),show (1:ℤ)*(0-2+1) = -1 by decide,sign_neg_one,
      neg_one_smul]
  rw [c.raw J.v J.grade.1,c.projection,J.unit,E.rightUnit,J.chain,map_smul,map_add,
    c.endpoint,W.central,h,map_neg,LinearMap.neg_apply,neg_smul]
  abel

theorem difference (J : Gauge.Lift W E t) :
    ∃ H : L k A, Grade g (-2) H ∧ D.d H = coeval z J.v - c.F 1 :=
  ⟨hom D c.F J.v,c.grade_hom J.grade.2,c.compare J⟩

#print axioms raw_cell
#print axioms endpoint
#print axioms compare
#print axioms difference
end Single
end Crossing
end HigherReconstruction.Characteristic.DiagonalBar
end
