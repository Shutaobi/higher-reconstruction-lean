import HigherReconstruction.HHBarCharOrderedCut

/-! In the commutator with b the extra cut cancels, so that
the defect is a true coderivation; only the adjacent product remains. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Ordered
variable {D : RawDG k g} {s r : ℤ} {x y : L k A}
set_option maxHeartbeats 1100000


theorem pair_sign (hx : Grade g 0 x) (hy : Grade g s y) (p : ℤ) :
    (signOp g p).comp (pair g x y s) =
      koszulSign k (p*s) • (pair g x y s).comp (signOp g p) := by
  apply ext_word
  intro w
  rw [LinearMap.comp_apply,signOp_grade _ (pair_grade _ _ _ _ hx hy w),
    LinearMap.smul_apply,LinearMap.comp_apply,signOp_word,map_smul,
    smul_smul,mul_add,koszulSign_add,mul_comm]

theorem precedes (hx : put g s x ∈ D.bar.cycles s) :
    D.b.comp (put g s x) = koszulSign k s • (put g s x).comp D.b := by
  have c : D.bar.diff s (put g s x) = 0 := hx.2
  exact sub_eq_zero.mp c

theorem cross_chain (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s) :
    (twice g 1 D.b).comp (cross g x y s) =
      koszulSign k s • (cross g x y s).comp (twice g 1 D.b) := by
  have e := precedes hx
  rw [sign_zero,one_smul] at e
  have t : D.b.comp ((put g 0 x).comp (signOp g s)) =
      koszulSign k s • ((put g 0 x).comp (signOp g s)).comp D.b := by
    rw [← LinearMap.comp_assoc,e,LinearMap.comp_assoc,LinearMap.comp_assoc,D.form.sign,
      mul_one,LinearMap.comp_smul,smul_smul,sign_square,one_smul]
  have u : (signOp g 1).comp ((put g 0 x).comp (signOp g s)) =
      ((put g 0 x).comp (signOp g s)).comp (signOp g 1) := by
    rw [← LinearMap.comp_assoc,(show Form g 0 (put g 0 x) from hx.1).sign 1,mul_zero,
      sign_zero,one_smul,LinearMap.comp_assoc,signOp_add,LinearMap.comp_assoc,signOp_add,add_comm]
  unfold cross twice
  simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,LinearMap.id_comp,
    LinearMap.comp_id,t,u,precedes hy,TensorProduct.map_smul_left,
    TensorProduct.map_smul_right,smul_add]

theorem flags_chain (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s) :
    (twice g 1 D.b).comp (flags g x y s) -
      koszulSign k s • (flags g x y s).comp (twice g 1 D.b) =
    twice g (s+1) (D.bar.diff s (pair g x y s)) := by
  have gx : Grade g 0 x := ((DG.strict_iff D.presentation _ _).mp hx).1
  have gy : Grade g s y := ((DG.strict_iff D.presentation _ _).mp hy).1
  rw [flags,LinearMap.comp_add,LinearMap.add_comp,smul_add,cross_chain hx hy]
  change _ = twice g (s+1) (D.b.comp (pair g x y s) - koszulSign k s • (pair g x y s).comp D.b)
  unfold twice
  simp only [LinearMap.add_comp,LinearMap.comp_add,← TensorProduct.map_comp,
    LinearMap.id_comp,LinearMap.comp_id,signOp_add,pair_sign gx gy 1,D.form.sign s,
    one_mul,mul_one,show 1+s = s+1 from add_comm _ _,
    TensorProduct.map_smul_left,TensorProduct.map_smul_right,tm_sub_left,
    tm_sub_right,smul_add,smul_smul,sign_square,one_smul]
  abel

theorem pair_relative (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s) :
    Relative LinearMap.id (signOp g (s+1)) (D.bar.diff s (pair g x y s)) := by
  have b : deconcat.comp D.b = (twice g 1 D.b).comp deconcat := D.form.2
  change deconcat.comp (D.bar.diff s (pair g x y s)) =
    (twice g (s+1) (D.bar.diff s (pair g x y s))).comp deconcat
  rw [← flags_chain hx hy]
  change deconcat.comp (D.b.comp (pair g x y s) - koszulSign k s • (pair g x y s).comp D.b) = _
  rw [LinearMap.comp_sub,LinearMap.comp_smul,← LinearMap.comp_assoc,b,← LinearMap.comp_assoc,
    pair_cut,LinearMap.comp_assoc,pair_cut,LinearMap.comp_assoc (f:=D.b),b,
    LinearMap.sub_comp,LinearMap.smul_comp,LinearMap.comp_assoc,LinearMap.comp_assoc]

#print axioms cross_chain
#print axioms pair_relative
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
