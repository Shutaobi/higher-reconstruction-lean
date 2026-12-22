
import HigherReconstruction.MoserCyclicCutImage
import HigherReconstruction.MoserCyclicSpan
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k]

theorem cut_trace_test (x : Words (k:=k) (order (X:=X))) :
    x ∈ boundary order ↔ ∀ n, truncate n x ∈ trueJetComms k X n := by
  rw [mem_boundary]
  constructor
  · intro h n
    exact trueJetComms_iff.mpr (fun i => h i.val)
  · intro h d
    exact trueJetComms_iff.mp (h (d+1)) ⟨d,Nat.lt_succ_self d⟩

theorem intersection_finite_word_sums :
    @closure _ (wordsTopology (k:=k) (order (X:=X)))
      ((genuineComms (k:=k) (order (X:=X)) : Submodule k (Words (k:=k) (order (X:=X)))) : Set (Words (k:=k) order)) =
      ((⨅ n : ℕ, finiteComms (k:=k) order ⊔ LinearMap.ker (truncate n) :
        Submodule k (Words (k:=k) (order (X:=X)))) : Set (Words (k:=k) (order (X:=X)))) := by
  rw [closure_true_comms,closure_finiteComms]
  ext x
  change x ∈ boundary order ↔ x ∈ ⨅ n : ℕ, finiteComms order ⊔ LinearMap.ker (truncate n)
  rw [cut_trace_test,Submodule.mem_iInf]
  refine forall_congr' fun n => ?_
  rw [← actual_finite_word_comm_image,Submodule.mem_sup]
  constructor
  · rintro ⟨y,hy,e⟩
    refine ⟨y,hy,x-y,LinearMap.mem_ker.mpr ?_,?_⟩
    · change truncate n (x-y) = 0
      rw [map_sub,←e,sub_self]
    · abel
  · rintro ⟨y,hy,z,hz,rfl⟩
    exact ⟨y,hy,by rw [map_add,LinearMap.mem_ker.mp hz,add_zero]⟩

#print axioms intersection_finite_word_sums
end HigherReconstruction.Moser.CyclicComplete

