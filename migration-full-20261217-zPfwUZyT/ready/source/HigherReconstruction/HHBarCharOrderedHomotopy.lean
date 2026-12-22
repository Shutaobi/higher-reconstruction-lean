import HigherReconstruction.HHBarCharOrderedEnds

/-!
The strict left Leibniz relation for insertion, proved directly
up to the ordered double-insertion boundary. This is what accounts
for the two extra exterior factors at each step of the exponential.
-/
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


theorem commute_pair (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s)
    (v : V k A) :
    D.b (pair g x y s v) =
      put g (s+1) (D.mul x y) v + koszulSign k s • pair g x y s (D.b v) := by
  have e := LinearMap.congr_fun (product hx hy) v
  exact sub_eq_iff_eq_add.mp e

theorem homotopy (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s)
    (z : D.bar.cycles p) :
    koszulSign k (p+1) • insert g (s+1) (D.mul x y) (symbol z) +
        (D.mul x).comp (insert g s y (symbol z)) -
        koszulSign k ((p+1)*s) • (D.mul y).comp (insert g 0 x (symbol z)) =
      -defect D (p+s) ((symbol z).comp (pair g x y s)) := by
  have gx : Grade g 0 x := ((DG.strict_iff D.presentation _ _).mp hx).1
  apply LinearMap.ext
  intro v
  calc
    _ = defect D p (symbol z) (pair g x y s v) -
        defect D (p+s) ((symbol z).comp (pair g x y s)) v := by
      rw [defect_val,defect_val,commute_pair hx hy,front_pair,back_pair hx hy,
        theta_grade _ gx,zero_add,mul_one]
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.sub_apply,
        LinearMap.smul_apply,LinearMap.comp_apply,smul_add,smul_smul,sign_square,one_smul,
        insert_apply,show p+s+1=p+1+s by omega,koszulSign_add (p+1) s]
      abel
    _ = _ := by rw [symbol_closed,LinearMap.zero_apply,zero_sub,LinearMap.neg_apply]

theorem homotopy_exact (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s)
    (z : D.bar.cycles p) :
    koszulSign k (p+1) • insert g (s+1) (D.mul x y) (symbol z) +
        (D.mul x).comp (insert g s y (symbol z)) -
        koszulSign k ((p+1)*s) • (D.mul y).comp (insert g 0 x (symbol z)) ∈
      exacts D (p+s+1) := by
  rw [homotopy hx hy]
  apply Submodule.neg_mem
  apply defect_exact
  intro w
  rw [LinearMap.comp_apply,show degree g w + (p+s) = degree g w + s + p by omega]
  exact symbol_grade z (pair_grade _ _ _ _ ((DG.strict_iff D.presentation _ _).mp hx).1
    ((DG.strict_iff D.presentation _ _).mp hy).1 w)

theorem member (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g s y ∈ D.bar.cycles s)
    (z : D.bar.cycles p) (U : Submodule k (Co k A)) (bound : exacts D (p+s+1) ≤ U)
    (a : (D.mul x).comp (insert g s y (symbol z)) ∈ U)
    (b : (D.mul y).comp (insert g 0 x (symbol z)) ∈ U) :
    insert g (s+1) (D.mul x y) (symbol z) ∈ U := by
  have e := U.add_mem (bound (homotopy_exact hx hy z))
    (U.smul_mem (koszulSign k ((p+1)*s)) b)
  rw [sub_add_cancel] at e
  have f := U.smul_mem (koszulSign k (p+1)) (U.sub_mem e a)
  rw [add_sub_cancel_right,smul_smul,sign_square,one_smul] at f
  exact f

#print axioms homotopy
#print axioms member
end Ordered
end HigherReconstruction.Characteristic.DiagonalBar
