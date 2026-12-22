import HigherReconstruction.HHBarCharGauge

/-!
Read a two-ended bar cochain against a gauge generator. Moving the
outer coefficients through the marked slot gives a finite Leibniz
operator on *all* cochains, not just their zero-ary evaluations.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Gauge
variable {D : RawDG k g} {x y : L k A} {s : ℤ}
set_option maxHeartbeats 800000

open Ordered (insert exacts)
variable {H : Op k A} {P : Module.End k (Co k A)}
variable (D : RawDG k g) in
def post (a : L k A) : Module.End k (Co k A) where
  toFun f := (D.mul a).comp f
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _


def response (D : RawDG k g) (p : ℤ) (x y : L k A) : Module.End k (Co k A) :=
  (post D y).comp (insert g 0 x) - koszulSign k (p+1) • (post D x).comp (insert g (-1) y)

theorem response_apply (D : RawDG k g) (p : ℤ) (x y : L k A) (f : Co k A) (v : V k A) :
    response D p x y f v = D.mul y (f (put g 0 x v)) -
      koszulSign k (p+1) • D.mul x (f (put g (-1) y v)) := rfl

theorem response_cell (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g (-1) y ∈ D.bar.cycles (-1))
    (p : ℤ) (f : Co k A) (a b : L k A) (w : V k A) :
    evaluate D (p+1) f (two D x y (letter a*w*letter b)) =
      evaluate D (p+1) (response D p x y f) (letter a*w*letter b) := by
  have cy (a : L k A) : D.mul a y = D.mul y a := by
    have e := Ordered.central hy a
    rw [neg_add_cancel,theta_zero] at e
    exact e.symm
  have cx : D.mul x (θ g (p+1) (θ g 1 a)) = D.mul (θ g (p+1) a) x := by
    have e := Ordered.central hx (θ g (p+1) (θ g 1 a))
    rw [zero_add,theta_comm,theta_twice] at e
    exact e
  have gx := ((DG.strict_iff D.presentation _ _).mp hx).1
  rw [two_apply,map_sub,odd_cell,even_cell,right_apply,
    mul_assoc (letter (θ g 1 a)),left_apply,← mul_assoc (letter (D.mul x _)),
    eval_cell,eval_cell,eval_cell,response_apply,theta_mul,theta_mul,even_theta hy,
    theta_grade _ gx,zero_add,mul_one,map_smul,LinearMap.smul_apply]
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,map_smul,map_sub]
  rw [cy (θ g 1 b),← D.assoc _ y,cy (f _),cx]
  simp only [D.assoc]

theorem response_eval (hx : put g 0 x ∈ D.bar.cycles 0) (hy : put g (-1) y ∈ D.bar.cycles (-1))
    (p : ℤ) (f : Co k A) (v : V k A) (hv : v ∈ AtLeast k A 2) :
    evaluate D (p+1) f (two D x y v) = evaluate D (p+1) (response D p x y f) v := by
  refine on_cells (P:=fun w => evaluate D (p+1) f (two D x y w) =
    evaluate D (p+1) (response D p x y f) w) v hv ?_ ?_ ?_ (fun a w b => response_cell hx hy p f a b w)
  · simp
  · intro x y h j; rw [map_add,map_add,map_add,h,j]
  · intro r x h; rw [map_smul,map_smul,map_smul,h]

#print axioms response_eval
end Gauge
end HigherReconstruction.Characteristic.DiagonalBar
