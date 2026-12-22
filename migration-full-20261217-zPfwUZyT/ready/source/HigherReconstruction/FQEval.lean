import HigherReconstruction.FQStrip

/-!
# Finite-depth evaluation of arbitrary formal path series
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer
open Edge Vanish
universe u v
variable {R : Type u} [CommRing R] {S : Type v} [Ring S] [Algebra R S]
  {b : Weyl.Vec R} {I : Ideal R}



variable (D : Diagram b S)

def step (F : Paths R →ₗ[R] S) : Paths R →ₗ[R] S where
  toFun x := (∑ i : V, coeff (R:=R) i [] x • D.E i) +
    ∑ a : Edge, D.X a * F (strip (R:=R) a x)
  map_add' x y := by
    simp only [map_add,add_smul,mul_add,Finset.sum_add_distrib]
    abel
  map_smul' r x := by
    simp only [map_smul,smul_assoc,mul_smul_comm,RingHom.id_apply,smul_add,Finset.smul_sum]

def stage : ℕ → Paths R →ₗ[R] S
  | 0 => 0
  | n+1 => step D (stage n)

theorem stage_succ (n : ℕ) (x : Paths R) :
    stage D (n+1) x = (∑ i : V, coeff (R:=R) i [] x • D.E i) +
      ∑ a : Edge, D.X a * stage D n (strip (R:=R) a x) := rfl

theorem stage_vertex (n : ℕ) (i : V) : stage D (n+1) (e i) = D.E i := by
  rw [stage_succ]
  simp [coeff_e,ite_smul,strip_vertex]

theorem vertex_edge (i : V) (a : Edge) :
    D.E i * D.X a = if i = src a then D.X a else 0 := by
  conv_lhs => rhs;rw [←D.source a]
  rw [←mul_assoc,D.ortho]
  split
  · next h => rw [h,D.source]
  · rw [zero_mul]

theorem stage_left (n : ℕ) (i : V) (x : Paths R) :
    stage D n (e i*x) = D.E i * stage D n x := by
  cases n with
  | zero => simp [stage]
  | succ n =>
    rw [stage_succ,stage_succ,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      rw [left,mul_smul_comm,D.ortho]
      by_cases h : i = j
      · subst i;rw [if_pos rfl,if_pos rfl]
      · rw [if_neg h,if_neg (Ne.symm h),zero_smul,smul_zero]
    · apply Finset.sum_congr rfl
      intro a _
      rw [strip_left,←mul_assoc,vertex_edge]
      split <;> simp

theorem stage_edge (n : ℕ) (a : Edge) (x : Paths R) :
    stage D (n+1) (arrow a*x) = D.X a * stage D n x := by
  rw [stage_succ]
  simp only [coeff_prepend_nil,zero_smul,Finset.sum_const_zero,zero_add]
  rw [Finset.sum_eq_single a]
  · rw [strip_edge,if_pos rfl,stage_left,←mul_assoc,D.target]
  · intro a' _ ha
    rw [strip_edge,if_neg ha,map_zero,mul_zero]
  · simp

#print axioms stage_edge
#print axioms stage_vertex
end HigherReconstruction.D5Contact.Formal.Geometry.Moment.Transfer

