import HigherReconstruction.XZBarCup

/-!
# Actual evaluations of the suspended bar differential

A degree-t functional sends a word w to the scalar coefficient in
A^(deg(w)+t). The extension to the outer factors includes the sign of
the map degree crossing those two factors. The right action is the
graded right action from XZModelLink, equal on A to left multiplication.
Every degree −1 coboundary has zero restriction on both shuffle families.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

abbrev Functional (k : Type u) [Field k] := BW k →ₗ[k] k

def applyOuter (t : ℤ) (f : Functional k) : Outer k →ₗ[k] k :=
  linearCombination k (fun p => sgn k (t*(p.1+p.2.2)) *
    gradedMul p.1 (p.2.2+(deg p.2.1+t)) 1
      (gradedMul p.2.2 (deg p.2.1+t) 1 (f (atom p.2.1))))

theorem left_outer (t : ℤ) (f : Functional k) (a : ℤ) (w : List ℤ) :
    applyOuter t f (left a (atom w)) =
      sgn k (t*a) * gradedMul a (deg w+t) 1 (f (atom w)) := by
  simp [applyOuter,left,atom,gradedMul]

theorem right_outer (t : ℤ) (f : Functional k) (a : ℤ) (w : List ℤ) :
    applyOuter t f (right a (atom w)) =
      sgn k (t*a) * rightAct a (deg w+t) 1 (f (atom w)) := by
  rw [← left_eq_right]
  simp [applyOuter,right,atom,gradedMul]

theorem both_outer (t : ℤ) (f : Functional k) (a : ℤ) (w : BW k) :
    applyOuter t f (left a w) = applyOuter t f (right a w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hw hw' => simp only [map_add,hw,hw']
  | single u c =>
    rw [show single u c = c • atom u by simp [atom,smul_single]]
    simp only [map_smul,left_outer,right_outer,left_eq_right]

theorem inner_outer (t : ℤ) (f : Functional k) (w : BW k) :
    applyOuter t f (inner w) = f w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hw hw' => simp only [map_add,hw,hw']
  | single u c =>
    rw [show single u c = c • atom u by simp [atom,smul_single]]
    suffices he : applyOuter t f (inner (atom u)) = f (atom u) by simp [he]
    simp [applyOuter,inner,atom,sgn,gradedMul]

/-- Differential −(−1)^t f ∘ dBar. -/
def barD (t : ℤ) (f : Functional k) : Functional k :=
  (-sgn k t) • ((applyOuter t f).comp dBar)

theorem barD_apply (t : ℤ) (f : Functional k) (u : BW k) :
    barD t f u = -sgn k t * applyOuter t f (dBar u) := rfl

theorem barD_zero_shuffle (t : ℤ) (f : Functional k) (n : ℕ) :
    barD t f (p n) = 0 ∧ barD t f (h n) = 0 := by
  cases n with
  | zero =>
    rw [barD_apply,barD_apply,shuffle_p_zero,shuffle_h_zero]
    simp [both_outer]
  | succ n =>
    rw [barD_apply,barD_apply,shuffle_p_succ,shuffle_h_succ]
    simp [both_outer]

theorem read_boundary (f : Functional k) : readBar (barD (-1) f) = 0 := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;>
    simp [readBar,(barD_zero_shuffle _ _ n).1,(barD_zero_shuffle _ _ n).2]

theorem boundary_obstruction {f g : Functional k} (he : ∃ v, f-g = barD (-1) v) :
    readBar f = readBar g := by
  obtain ⟨v,hv⟩ := he
  have hp (n : ℕ) : f (p n) = g (p n) := by
    apply sub_eq_zero.mp; change (f-g) (p n) = 0
    rw [hv]; exact (barD_zero_shuffle _ _ _).1
  have hh (n : ℕ) : f (h n) = g (h n) := by
    apply sub_eq_zero.mp; change (f-g) (h n) = 0
    rw [hv]; exact (barD_zero_shuffle _ _ _).2
  simp [readBar,hp,hh]

def IsCycle (f : Functional k) : Prop := ∀ w, applyOuter 0 f (dBar (atom w)) = 0

theorem cycle_barD_zero {f : Functional k} (hf : IsCycle f) : barD 0 f = 0 := by
  apply LinearMap.ext; intro u
  change barD 0 f u = 0
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hu hu' => rw [map_add,hu,hu',add_zero]
  | single w c =>
    rw [show single w c = c • atom w by simp [atom,smul_single],map_smul,
      barD_apply,hf,mul_zero,smul_zero]

theorem cocycle_formula (f : Functional k) (w : List ℤ) :
    applyOuter 0 f (dBar (atom w)) =
    applyOuter 0 f (first w) - applyOuter 0 f (last w) + f (inside w) := by
  rw [dBar_apply,F_atom,R_atom,I_atom,map_add,map_sub,inner_outer]

theorem last_formula (f : Functional k) (w : List ℤ) (a : ℤ) :
    applyOuter 0 f (last (w++[a])) =
      sgn k ((a-1)*deg w) * gradedMul a (deg w) 1 (f (atom w)) := by
  rw [last_apply,map_smul,← both_outer,left_outer]
  simp [sgn]

theorem first_formula (f : Functional k) (w : List ℤ) (a : ℤ) :
    applyOuter 0 f (first (a::w)) = gradedMul a (deg w) 1 (f (atom w)) := by
  rw [first,left_outer]; simp [sgn]

#print axioms read_boundary
#print axioms boundary_obstruction
#print axioms cycle_barD_zero
end HigherReconstruction.AbsoluteFixture.Shuffle
