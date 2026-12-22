import HigherReconstruction.OddRoofGraphComponents
/-! The ordered, noncommutative universal input expands in its true
tensor algebra; no factorial or symmetrization enters. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.BarTriangular HigherReconstruction.BarVariation
  HigherReconstruction.HHBarMap HigherReconstruction.Characteristic.Unfold
set_option maxHeartbeats 800000

namespace DiscChart
variable {k I J : Type*} [Field k]

variable {A : Type*}

theorem sum_cons {V : Type*} [AddCommMonoid V] [Fintype J] {n : ℕ}
    (f : (Fin (n+1) → J) → V) :
    ∑ b, f b = ∑ j, ∑ b : Fin n → J, f (Fin.cons j b) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => J)) f, Fintype.sum_prod_type]
  rfl

theorem inputs_cons (θ : I → Letters k A) {n : ℕ} (x : Fin (n+1) → I) :
    Smith.inputs θ (List.ofFn x) =
      letter (θ (x 0)) * Smith.inputs θ (List.ofFn (fun p : Fin n => x p.succ)) := by
  rw [List.ofFn_succ,Smith.inputs,Smith.inputs,List.map_cons,List.prod_cons]
  rfl

def mix [Fintype J] (D : I → J → k) (θ : J → Letters k A) (i : I) : Letters k A :=
  ∑ j, D i j • θ j

theorem input_expansion [Fintype J] (D : I → J → k) (θ : J → Letters k A)
    {n : ℕ} (a : Fin n → I) :
    Smith.inputs (mix D θ) (List.ofFn a) =
      ∑ b : Fin n → J, (∏ r, D (a r) (b r)) • Smith.inputs θ (List.ofFn b) := by
  induction n with
  | zero => simp [Smith.inputs]
  | succ n ih =>
    rw [inputs_cons,ih,mix,map_sum,Finset.sum_mul,sum_cons
      (fun b : Fin (n+1) → J => (∏ r, D (a r) (b r)) • Smith.inputs θ (List.ofFn b))]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro b _
    rw [map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,Fin.prod_univ_succ,
      inputs_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]

#print axioms sum_cons
#print axioms inputs_cons
#print axioms input_expansion
end DiscChart
end HigherReconstruction.OddRoof
