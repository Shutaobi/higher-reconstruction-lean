import Mathlib.Data.Real.Basic
import HigherReconstruction.HHAngularGraphGround

noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial

/-- Fix the horizontal coordinate first, then the vertical coordinate. -/
def axes : Fin 2 ≃ Slot 1 0 :=
  finTwoEquiv.trans ((Equiv.uniqueProd Bool (Fin 1)).symm.trans
    (Equiv.sumEmpty (Fin 1 × Bool) (Fin 0)).symm)

private def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

private theorem other_ne (i : Fin 2) : other i ≠ i := by
  by_cases h : i = 0
  · simp [other, h]
  · simpa [other, h] using Ne.symm h

/-- In row order: the anchor to the moving point, then the moving point
back to the anchor. There are no ground vertices. -/
def graph : Graph 1 0 where
  src := axes.symm
  dst e := .inl (other (axes.symm e))
  proper e h := other_ne (axes.symm e) (Sum.inl.inj h)
  simple := by
    intro e f h
    exact axes.symm.injective (congrArg Prod.fst h)

def radMinus (x y : ℝ) : ℝ := x ^ 2 + (y - 1) ^ 2
def radPlus (x y : ℝ) : ℝ := x ^ 2 + (y + 1) ^ 2
def density (x y : ℝ) : ℝ := 4 * x / (radMinus x y * radPlus x y)

def explicitRows (x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1-y) / radMinus x y + (y+1) / radPlus x y,
      x / radMinus x y - x / radPlus x y;
     (1-y) / radMinus x y - (y+1) / radPlus x y,
      x / radMinus x y + x / radPlus x y]

theorem explicitRows_det (x y : ℝ) : (explicitRows x y).det = density x y := by
  rw [explicitRows, Matrix.det_fin_two_of]
  simp only [density, div_eq_mul_inv, mul_inv]
  ring

theorem density_reflect (x y : ℝ) : density (-x) y = -density x y := by
  simp only [density, radMinus, radPlus, neg_sq, mul_neg, neg_div]

private def firstArg (x y dx dy : ℝ) : ℝ :=
  (x * dy - (y - 1) * dx) / radMinus x y

private def secondArg (x y dx dy : ℝ) : ℝ :=
  (x * dy - (y + 1) * dx) / radPlus x y

private theorem arg_minus (x y dx dy : ℝ) :
    dArg (x, y - 1) (dx, dy) = firstArg x y dx dy := by
  simp only [dArg, radius, firstArg, radMinus, pow_two]

private theorem arg_plus (x y dx dy : ℝ) :
    dArg (x, y + 1) (dx, dy) = secondArg x y dx dy := by
  simp only [dArg, radius, secondArg, radPlus, pow_two]

private theorem arg_neg_both (x y dx dy : ℝ) :
    dArg (-x, -y) (-dx, -dy) = dArg (x, y) (dx, dy) := by
  change ((-x) * (-dy) - (-y) * (-dx)) / ((-x) * (-x) + (-y) * (-y)) =
    (x * dy - y * dx) / (x * x + y * y)
  simp only [neg_mul_neg]

private theorem arg_flip_x (x y dx dy : ℝ) :
    dArg (-x, y) (-dx, dy) = -dArg (x, y) (dx, dy) := by
  change ((-x) * dy - y * (-dx)) / ((-x) * (-x) + y * y) =
    -((x * dy - y * dx) / (x * x + y * y))
  rw [show (-x) * dy - y * (-dx) = -(x * dy - y * dx) by ring,
    neg_mul_neg, neg_div]

private theorem form_forward (q h : Chart ℝ 1 0) :
    form q h 0 (.inl 1) =
      firstArg (q (axes 0)) (q (axes 1)) (h (axes 0)) (h (axes 1)) -
      secondArg (q (axes 0)) (q (axes 1)) (h (axes 0)) (h (axes 1)) := by
  change dArg (q (axes 0) - 0, q (axes 1) - 1)
      (h (axes 0) - 0, h (axes 1) - 0) -
    dArg (q (axes 0) - 0, q (axes 1) - (-1))
      (h (axes 0) - 0, h (axes 1) - (-0)) = _
  simp only [neg_zero, sub_zero, sub_neg_eq_add, arg_minus, arg_plus]

private theorem form_backward (q h : Chart ℝ 1 0) :
    form q h 1 (.inl 0) =
      firstArg (q (axes 0)) (q (axes 1)) (h (axes 0)) (h (axes 1)) +
      secondArg (q (axes 0)) (q (axes 1)) (h (axes 0)) (h (axes 1)) := by
  change dArg (0 - q (axes 0), 1 - q (axes 1))
      (0 - h (axes 0), 0 - h (axes 1)) -
    dArg (0 - q (axes 0), 1 - (-q (axes 1)))
      (0 - h (axes 0), 0 - (-h (axes 1))) = _
  have za : (0 - q (axes 0), 1 - q (axes 1)) =
      (-q (axes 0), -(q (axes 1) - 1)) := by
    apply Prod.ext <;> dsimp <;> ring
  have va : (0 - h (axes 0), 0 - h (axes 1)) =
      (-h (axes 0), -h (axes 1)) := by
    apply Prod.ext <;> dsimp <;> ring
  have zb : (0 - q (axes 0), 1 - (-q (axes 1))) =
      (-q (axes 0), q (axes 1) + 1) := by
    apply Prod.ext <;> dsimp <;> ring
  have vb : (0 - h (axes 0), 0 - (-h (axes 1))) =
      (-h (axes 0), h (axes 1)) := by
    apply Prod.ext <;> dsimp <;> ring
  rw [za, va, zb, vb, arg_neg_both, arg_flip_x, arg_minus, arg_plus, sub_neg_eq_add]

private theorem different_axes : axes (0 : Fin 2) ≠ axes 1 :=
  fun e => (by decide : (0 : Fin 2) ≠ 1) (axes.injective e)

private theorem single_xx :
    (Pi.single (M := fun _ : Slot 1 0 => ℝ) (axes 0) 1) (axes 0) = 1 := by
  first | rfl | simp

private theorem single_yy :
    (Pi.single (M := fun _ : Slot 1 0 => ℝ) (axes 1) 1) (axes 1) = 1 := by
  first | rfl | simp

private theorem single_xy :
    (Pi.single (M := fun _ : Slot 1 0 => ℝ) (axes 0) 1) (axes 1) = 0 := by
  first | rfl | simp [Pi.single_apply, Ne.symm different_axes]

private theorem single_yx :
    (Pi.single (M := fun _ : Slot 1 0 => ℝ) (axes 1) 1) (axes 0) = 0 := by
  first | rfl | simp [Pi.single_apply, different_axes]

private theorem row_entry (q : Chart ℝ 1 0) (i j : Fin 2) :
    (graph.rows q).submatrix axes axes i j =
      form q (Pi.single (axes j) 1) i (.inl (other i)) := by
  change form q (Pi.single (axes j) 1) (axes.symm (axes i))
    (.inl (other (axes.symm (axes i)))) = _
  rw [Equiv.symm_apply_apply]

theorem rows_explicit (q : Chart ℝ 1 0) :
    (graph.rows q).submatrix axes axes = explicitRows (q (axes 0)) (q (axes 1)) := by
  ext i j
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> rw [row_entry]
  · change form q (Pi.single (axes 0) 1) 0 (.inl 1) =
      (1 - q (axes 1)) / radMinus (q (axes 0)) (q (axes 1)) +
        (q (axes 1) + 1) / radPlus (q (axes 0)) (q (axes 1))
    rw [form_forward, single_xx, single_xy]
    simp only [firstArg, secondArg, div_eq_mul_inv]
    ring
  · change form q (Pi.single (axes 1) 1) 0 (.inl 1) =
      q (axes 0) / radMinus (q (axes 0)) (q (axes 1)) -
        q (axes 0) / radPlus (q (axes 0)) (q (axes 1))
    rw [form_forward, single_yx, single_yy]
    simp only [firstArg, secondArg, div_eq_mul_inv]
    ring
  · change form q (Pi.single (axes 0) 1) 1 (.inl 0) =
      (1 - q (axes 1)) / radMinus (q (axes 0)) (q (axes 1)) -
        (q (axes 1) + 1) / radPlus (q (axes 0)) (q (axes 1))
    rw [form_backward, single_xx, single_xy]
    simp only [firstArg, secondArg, div_eq_mul_inv]
    ring
  · change form q (Pi.single (axes 1) 1) 1 (.inl 0) =
      q (axes 0) / radMinus (q (axes 0)) (q (axes 1)) +
        q (axes 0) / radPlus (q (axes 0)) (q (axes 1))
    rw [form_backward, single_yx, single_yy]
    simp only [firstArg, secondArg, div_eq_mul_inv]
    ring

theorem graph_det (q : Chart ℝ 1 0) :
    (graph.rows q).det = density (q (axes 0)) (q (axes 1)) := by
  rw [← Matrix.det_submatrix_equiv_self axes, rows_explicit, explicitRows_det]

def reflect (q : Chart ℝ 1 0) : Chart ℝ 1 0 :=
  fun e => if e = axes 0 then -q e else q e

theorem graph_det_reflect (q : Chart ℝ 1 0) :
    (graph.rows (reflect q)).det = -(graph.rows q).det := by
  have hx : reflect q (axes 0) = -q (axes 0) := if_pos rfl
  have hy : reflect q (axes 1) = q (axes 1) := if_neg (Ne.symm different_axes)
  rw [graph_det, graph_det, hx, hy, density_reflect]

#print axioms rows_explicit
#print axioms graph_det
#print axioms graph_det_reflect
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.RealTwoAerial
end
