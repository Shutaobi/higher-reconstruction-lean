import HigherReconstruction.HHBarCharBiCochainDefect
import HigherReconstruction.HHBarCharBiEval

/-! Boundary compatibility for the literal two-ended algebraic bar.
No closedness hypothesis is imposed on the Hochschild cochain. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap

variable {k A : Type*} [Field k] {g : A → ℤ} {p q : ℤ}
variable (D : RawDG k g) {z : Op k A}

abbrev algebraicCoeval (p : ℤ) (z : Op k A) : Co k A :=
  evaluate D (p+1) (algebraicSymbol z)

theorem algebraicEvalTail (hz : Form g p z) (a b : L k A) (w : V k A) :
    evaluate D (p+1) (algebraicSymbol z) (letter a * right D b (parity g w)) =
      -(koszulSign k (p+1) • D.mul (θ g (p+1) a)
        (D.mul (conv D ((θ g 1).comp (algebraicSymbol z)) corestrict w) (θ g 1 b))) := by
  induction w using by_last with
  | zero => simp
  | add u v h j => simp only [map_add,mul_add,h,j,LinearMap.add_apply,smul_add,neg_add]
  | smul r i h =>
    simp only [map_smul,mul_smul_comm,h,LinearMap.smul_apply,smul_neg]
    rw [smul_comm]
  | empty => rw [parity_one,right_one,mul_zero,map_zero,conv_one,core_one]; simp
  | snoc w c =>
    have hs : ((θ g 1).comp (algebraicSymbol z)) w =
        koszulSign k (p+1) • algebraicSymbol z (parity g w) :=
      algebraicSymbol_sign hz w
    rw [parity_last,map_neg,right_apply,mul_neg,map_neg,← mul_assoc,eval_cell,conv_last,
      LinearMap.comp_apply,hs,theta_mul,theta_twice]
    simp only [map_smul,LinearMap.smul_apply,D.assoc,smul_smul,sign_square,one_smul]
    rfl

theorem algebraicCoeval_defect_cell (hz : Form g p z) (a b : L k A) (w : V k A) :
    D.d (algebraicCoeval D p z (letter a * w * letter b)) =
      koszulSign k (p+1) • algebraicCoeval D p z (bd D (letter a * w * letter b)) -
        algebraicCoeval D (p+1) (D.bar.diff p z) (letter a * w * letter b) := by
  unfold algebraicCoeval
  rw [eval_cell,leibniz,leibniz,theta_odd,theta_comm,algebraicSymbol_sign hz,
    algebraicTwoFacesDefect D hz,bd_cell]
  simp only [map_add,map_sub,eval_cell,eval_head,algebraicEvalTail D hz,theta_d]
  simp only [map_smul,map_add,map_sub,LinearMap.smul_apply,LinearMap.add_apply,
    LinearMap.sub_apply,map_neg,smul_sub,smul_add,smul_neg,smul_smul,sign_square,
    one_smul,sign_one,neg_one_mul,mul_neg_one]
  rw [theta_add g (p+1) 1 a]
  abel

theorem algebraicCoeval_defect (hz : Form g p z) {v : V k A}
    (h : v ∈ AtLeast k A 2) :
    D.d (algebraicCoeval D p z v) =
      koszulSign k (p+1) • algebraicCoeval D p z (bd D v) -
        algebraicCoeval D (p+1) (D.bar.diff p z) v := by
  apply on_cells (P:=fun w => D.d (algebraicCoeval D p z w) =
    koszulSign k (p+1) • algebraicCoeval D p z (bd D w) -
      algebraicCoeval D (p+1) (D.bar.diff p z) w) v h
  · simp
  · intro u v hu hv
    simp only [map_add,hu,hv,smul_add]
    abel
  · intro r v hv
    simp only [map_smul,hv,smul_sub]
    rw [smul_comm r (koszulSign k (p+1))]
  · intro a w b
    exact algebraicCoeval_defect_cell D hz a b w

theorem algebraicCoeval_grade (hz : Form g p z) {v : V k A} (hv : v ∈ piece k g q) :
    Grade g (p+1+q-1) (algebraicCoeval D p z v) := by
  refine eval_grade D (p+1) (algebraicSymbol z) ?_ hv
  intro n w hw
  rw [show n+(p+1)-1=n+p by omega]
  exact algebraicSymbol_grade hz hw

#print axioms algebraicEvalTail
#print axioms algebraicCoeval_defect_cell
#print axioms algebraicCoeval_defect
#print axioms algebraicCoeval_grade
#check algebraicCoeval_defect
end HigherReconstruction.Characteristic.DiagonalBar
