import HigherReconstruction.FQEval

/-!
# Multiplicativity from compatibility on the left and vanishing of long words
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S)

theorem stable_stage {n : ℕ} {u : S} (hu : Halt D n u) (x : Paths R) :
    u * stage D n x = u * stage D (n+1) x := by
  induction n generalizing u x with
  | zero => rw [Halt] at hu;rw [hu,zero_mul,zero_mul]
  | succ n ih =>
    rw [stage_succ D (n+1), stage_succ D n x, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [←mul_assoc,←mul_assoc]
    exact ih (follow hu a) _

theorem stabilize {n : ℕ} (h : Halt D n 1) (x : Paths R) :
    stage D n x = stage D (n+1) x := by
  simpa only [one_mul] using stable_stage D h x

theorem lift_mul (F : Paths R →ₗ[R] S)
    (fe : ∀ i, F (e i) = D.E i) (fa : ∀ a x, F (arrow a*x) = D.X a * F x)
    (fl : ∀ i x, F (e i * x) = D.E i * F x)
    {n : ℕ} {u : S} (hu : Halt D n u) (x y : Paths R) :
    u * F (x*y) = u * (F x * F y) := by
  induction n generalizing u x with
  | zero => rw [Halt] at hu;rw [hu,zero_mul,zero_mul]
  | succ n ih =>
    rw [decomposition x]
    simp only [add_mul,Finset.sum_mul,smul_mul_assoc,mul_assoc,map_add,map_sum,map_smul,
      fl,fa,fe,mul_add,Finset.mul_sum,mul_smul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [←mul_assoc,←mul_assoc]
    exact ih (follow hu a) _

theorem stage_mul {n : ℕ} (h : Halt D n 1) (x y : Paths R) :
    stage D (n+1) (x*y) = stage D (n+1) x * stage D (n+1) y := by
  have a (e : Edge) (z : Paths R) :
      stage D (n+1) (arrow e*z) = D.X e * stage D (n+1) z := by
    rw [stage_edge,stabilize D h z]
  simpa only [one_mul] using lift_mul D (stage D (n+1))
    (stage_vertex D n) a (stage_left D (n+1)) h x y

#print axioms stage_mul
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

