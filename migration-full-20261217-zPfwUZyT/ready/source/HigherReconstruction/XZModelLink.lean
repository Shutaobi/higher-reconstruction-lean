import HigherReconstruction.XZFullCorner
import HigherReconstruction.AbsoluteDiagonalCup
import HigherReconstruction.AbsoluteRelativeH0

/-!
# Compatibility of the explicit homogeneous coefficient algebra

The integer-graded algebra on the corner representatives has a copy
of k in each degree. The maps of the diagonal resolution use precisely
its e_R, e_L, u_R and u_L actions on the diagonal. No statement of
Morita invariance or of invariance of Hochschild cohomology under
quasi-isomorphisms is imported by these lemmas.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.XZ
universe u
variable {k : Type u} [Field k] {R : Type u} [CommRing R] {x z y : R}

theorem graded_assoc (i j l : ℤ) (a b c : k) :
    gradedMul (i+j) l (gradedMul i j a b) c =
      gradedMul i (j+l) a (gradedMul j l b c) := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> by_cases hl : l%2=0 <;>
    simp [gradedMul,sum_parity,hi,hj,hl,mul_assoc]

theorem graded_comm (i j : ℤ) (a b : k) :
    gradedMul i j a b = sgn k (i*j) * gradedMul j i b a := by
  have h : (i*j)%2=0 ↔ i%2=0 ∨ j%2=0 := by
    rw [Int.mul_emod]
    rcases show i%2=0 ∨ i%2=1 by omega with hi|hi <;>
    rcases show j%2=0 ∨ j%2=1 by omega with hj|hj <;> simp [hi,hj]
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> simp [sgn,gradedMul,h,hi,hj,mul_comm]

theorem period_inverse (k : Type u) [Field k] :
    gradedMul 2 (-2) (1 : k) 1 = 1 ∧ gradedMul (-2) 2 (1 : k) 1 = 1 := by
  simp [gradedMul]

theorem e_mul (j : ℤ) (v : k) : gradedMul 1 j 1 v = if j%2=0 then v else 0 := by
  simp [gradedMul]

theorem e_square (k : Type u) [Field k] : gradedMul 1 1 (1 : k) 1 = 0 := by
  simp [gradedMul]

/-- The right action uses the graded tensor sign, not ungraded multiplication. -/
def rightAct (i j : ℤ) (a v : k) : k := sgn k (i*j) * gradedMul j i v a

theorem left_eq_right (i j : ℤ) (a v : k) : gradedMul i j a v = rightAct i j a v :=
  graded_comm i j a v

theorem diag_E {t : ℤ} (f : cochains k t) (j : ℤ) (v : P k) :
    f.val (j+1) (shiftE j v) =
      sgn k t * rightAct 1 (j+t) 1 (f.val j v) := by
  rw [(equivariant f).eAct,← left_eq_right,e_mul]
  split <;> simp

theorem diag_E_left {t : ℤ} (f : cochains k t) (j : ℤ) (v : P k) :
    f.val (j+1) ((shiftE (k := k) j + shiftA (k := k) j) v) =
      sgn k t * gradedMul 1 (j+t) 1 (f.val j v) := by
  rw [LinearMap.add_apply,map_add,(equivariant f).aAct,add_zero,diag_E,← left_eq_right]

theorem diag_U {t : ℤ} (f : cochains k t) (j : ℤ) (v : P k) :
    f.val (j+2) v = rightAct 2 (j+t) 1 (f.val j v) ∧
    f.val (j+2) (shiftS v) = gradedMul 2 (j+t) 1 (f.val j v) := by
  rw [(equivariant f).uAct,← left_eq_right,(equivariant f).sAct]; simp [gradedMul]

theorem diag_signed_action {t : ℤ} (f : cochains k t) (ρ : Residue k x z y)
    (j : ℤ) (v : P k) :
    cycle ρ (1+(j+t)) (f.val (j+1) ((shiftE (k := k) j + shiftA (k := k) j) v)) =
    compose (j+t) (cycle ρ 1 (sgn k t)) (cycle ρ (j+t) (f.val j v)) := by
  rw [diag_E_left,cycle_mul]
  by_cases h : (j+t)%2=0 <;> simp [gradedMul,h]

theorem cycle_period (ρ : Residue k x z y) (r : ℤ) (a : k) :
    cycle ρ (r+2) a = cycle ρ r a := by
  have hr : rep ρ (r+2) a = rep ρ r a := by simp [rep_form]
  funext j; apply LinearMap.ext; intro v
  simp only [cycle,embed_apply,hr,← add_assoc,include_period]

theorem cycle_period_map (ρ : Residue k x z y) :
    cycle ρ 2 1 = projector ∧ cycle ρ (-2) 1 = projector := by
  constructor
  · exact (cycle_period ρ 0 1).trans (cycle_unit ρ)
  · exact (cycle_period ρ (-2) 1).symm.trans (cycle_unit ρ)

#print axioms graded_assoc
#print axioms graded_comm
#print axioms diag_signed_action
#print axioms cycle_period_map
end HigherReconstruction.AbsoluteFixture.XZ
