import HigherReconstruction.PaperJoins.Sec031OriginalAllMixedPBWComponentAndQ2Cut
import Mathlib.Algebra.Polynomial.Roots

/-! Moments for the very cardinal factors used inside the stored physical
odd interpolation. The grid order is unrestricted, and the field is the
original arbitrary characteristic-zero coefficient field. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
open scoped Classical BigOperators
open Polynomial
variable {k : Type} [Field k] [CharZero k]

/-- Textually the same factor as the private weights in physicalOddCF31;
the bridge below identifies it with its literal cardinal polynomial. -/
def graphNodeWeight31 (d : ℕ) (i : Fin (d+1)) (z : k) : k :=
  ∏ h : Fin (d+1), if h=i then 1 else (z-(h.val:k))/((i.val:k)-(h.val:k))


private def rawGraphCardinal31 (d : ℕ) (i : Fin (d+1)) : Polynomial k :=
  ∏ h ∈ (Finset.univ.erase i), Polynomial.C (((i.val:k)-(h.val:k))⁻¹) *
      (Polynomial.X - Polynomial.C (h.val:k))

omit [CharZero k] in
private theorem genuine_cardinal_product31 (d : ℕ) (i : Fin (d+1)) (z : k) :
    graphNodeWeight31 d i z = (rawGraphCardinal31 d i).eval z := by
  classical
  let f (h : Fin (d+1)) := if h=i then (1:k) else (z-(h.val:k))/((i.val:k)-(h.val:k))
  change (∏ h, f h) = _
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),
      show f i = 1 by simp [f],one_mul,rawGraphCardinal31,Polynomial.eval_prod]
  apply Finset.prod_congr rfl
  intro h hh
  have ne := (Finset.mem_erase.mp hh).1
  simp [f,ne,div_eq_mul_inv,mul_comm]

private theorem true_node_injective31 (d : ℕ) :
    Function.Injective (fun h : Fin (d+1) => (h.val:k)) := by
  intro i j h
  apply Fin.ext
  change (i.val:k) = (j.val:k) at h
  exact_mod_cast h

private theorem original_cardinal_at_node31 (d : ℕ) (i j : Fin (d+1)) :
    (rawGraphCardinal31 (k:=k) d i).eval (j.val:k) = if i=j then 1 else 0 := by
  classical
  rw [← genuine_cardinal_product31,graphNodeWeight31]
  by_cases h : i=j
  · subst j
    rw [if_pos rfl]
    apply Finset.prod_eq_one
    intro b _
    by_cases hb : b=i
    · rw [if_pos hb]
    · rw [if_neg hb,div_self (sub_ne_zero.mpr (fun h' => hb
        ((true_node_injective31 (k:=k) d h').symm)))]
  · rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [Ne.symm h]

omit [CharZero k] in
private theorem actual_cardinal_degree31 (d : ℕ) (i : Fin (d+1)) :
    (rawGraphCardinal31 (k:=k) d i).natDegree ≤ d := by
  classical
  let J := Finset.univ.erase i
  let F (h : Fin (d+1)) := Polynomial.C (((i.val:k)-(h.val:k))⁻¹) *
      (Polynomial.X - Polynomial.C (h.val:k))
  change (∏ b ∈ J,F b).natDegree ≤ d
  apply (Polynomial.natDegree_prod_le (s:=J) (f:=F)).trans
  calc
    _ ≤ ∑ _b ∈ J, 1 := by
      apply Finset.sum_le_sum
      intro h _
      apply (Polynomial.natDegree_C_mul_le _ _).trans
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (le_of_eq Polynomial.natDegree_X) (by simp))
    _ = d := by
      simp [J,Finset.card_erase_of_mem]

/-- No Lagrange library or imported interpolation result: degree and d+1
real original nodes force this finite polynomial identity. -/
theorem literal_graph_nodes_interpolate31 (d : ℕ) (p : Polynomial k) (hp : p.natDegree≤d)
    (z : k) :
    (∑ i : Fin (d+1), graphNodeWeight31 d i z * p.eval (i.val:k)) = p.eval z := by
  classical
  let S : Polynomial k := ∑ i : Fin (d+1), Polynomial.C (p.eval (i.val:k))*rawGraphCardinal31 d i
  have hdeg : S.natDegree ≤ d := by
    exact Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (fun i _ =>
      (Polynomial.natDegree_C_mul_le _ _).trans (actual_cardinal_degree31 d i))
  have difference : S-p = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (S-p) (true_node_injective31 d)
    · intro j
      simp [S,Polynomial.eval_finset_sum,original_cardinal_at_node31,mul_ite]
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le ((Polynomial.natDegree_sub_le _ _).trans (max_le hdeg hp))
  have hz := congrArg (fun f : Polynomial k => f.eval z) (sub_eq_zero.mp difference)
  simpa only [S,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    genuine_cardinal_product31,mul_comm] using hz

theorem actual_node_zeroth_moment31 (d : ℕ) (z : k) :
    (∑ i : Fin (d+1), graphNodeWeight31 d i z) = 1 := by
  simpa using literal_graph_nodes_interpolate31 d (1 : Polynomial k) (by simp) z

theorem actual_node_first_moment31 (d : ℕ) (hd : 0<d) (z : k) :
    (∑ i : Fin (d+1), graphNodeWeight31 d i z*(i.val:k)) = z := by
  simpa using literal_graph_nodes_interpolate31 d (Polynomial.X : Polynomial k) (by simpa using hd) z

variable {S : Type} [Fintype S] [DecidableEq S]

theorem original_grid_zeroth_moment31 (d : ℕ) (z : S → k) :
    (∑ a : S → Fin (d+1), ∏ i,graphNodeWeight31 d (a i) (z i)) = 1 := by
  rw [← Fintype.prod_sum (fun i : S => fun n : Fin (d+1) => graphNodeWeight31 d n (z i))]
  simp [actual_node_zeroth_moment31]

theorem original_grid_first_moment31 (d : ℕ) (hd : 0 < d) (z : S → k) (j : S) :
    (∑ a : S → Fin (d+1), (∏ i,graphNodeWeight31 d (a i) (z i)) * ((a j).val:k)) =
      z j := by
  classical
  let f (i : S) (n : Fin (d+1)) : k :=
    graphNodeWeight31 d n (z i) * (if i=j then (n.val:k) else 1)
  have prodEq (a : S → Fin (d+1)) :
      (∏ i,f i (a i)) = (∏ i,graphNodeWeight31 d (a i) (z i)) * ((a j).val:k) := by
    change (∏ i, graphNodeWeight31 d (a i) (z i) *
      (if i=j then ((a i).val:k) else 1)) = _
    rw [Finset.prod_mul_distrib]
    simp
  simp_rw [← prodEq]
  rw [← Fintype.prod_sum f]
  have each (i : S) : (∑ n, f i n) = if i=j then z j else 1 := by
    by_cases h : i=j
    · subst i
      simp [f,actual_node_first_moment31 d hd]
    · simp [f,h,actual_node_zeroth_moment31]
  simp_rw [each]
  simp

/-- Thus interpolation is genuinely exact on a vector-valued affine row
(in particular on any finite output Finsupp); the coefficients are the
physical weights, not an arbitrary cubature rule. -/
theorem original_odd_grid_actual_affine31 {V : Type} [AddCommGroup V] [Module k V]
    (d : ℕ) (hd : 0 < d) (z : S → k) (v0 : V) (slope : S → V) :
    (∑ a : S → Fin (d+1), (∏ i,graphNodeWeight31 d (a i) (z i)) •
      (v0 + ∑ j, ((a j).val:k) • slope j)) =
    v0 + ∑ j, z j • slope j := by
  classical
  simp only [smul_add,Finset.sum_add_distrib,← Finset.sum_smul,original_grid_zeroth_moment31,
      one_smul,Finset.smul_sum,← mul_smul]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_smul,original_grid_first_moment31 d hd]

#print axioms actual_node_first_moment31
#print axioms original_grid_first_moment31
#print axioms original_odd_grid_actual_affine31
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration.NativeOddPhysicalRows31
end
