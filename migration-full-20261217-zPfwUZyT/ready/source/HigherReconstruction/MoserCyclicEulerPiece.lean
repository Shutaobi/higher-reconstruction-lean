
import HigherReconstruction.MoserCyclicFixed
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology
open scoped Classical BigOperators
universe u
variable {k X : Type u} [Field k] [DecidableEq X] (w : X → ℕ)

variable [Fintype X]

theorem homogeneous_euler_neck (n : ℕ) (x : Piece (k:=k) w n) :
    (n:k) • neckProj w n x =
      neckProj w n ⟨∑ i, (w i:k) • pre k i (deriv k i x.val),by
        have g : ∀ i, pre k i (deriv k i x.val) ∈ homogeneous k w n := by
          intro i
          by_cases h : w i ≤ n
          · have e := pre_weight i (deriv_weight w i x.property).1
            rwa [Nat.add_sub_of_le h] at e
          · rw [(deriv_weight w i x.property).2 (Nat.lt_of_not_le h),map_zero]
            exact Submodule.zero_mem _
        exact Submodule.sum_mem _ (fun i _ => (homogeneous k w n).smul_mem _ (g i))⟩ := by
  apply embedNeck_inj w n
  rw [map_smul]
  change (n:k) • trace k X x.val = trace k X (∑ i, (w i:k) • pre k i (deriv k i x.val))
  rw [map_sum]
  simp only [map_smul]
  exact (euler_piece w x.property).symm

#print axioms homogeneous_euler_neck
end HigherReconstruction.Moser.CyclicComplete

