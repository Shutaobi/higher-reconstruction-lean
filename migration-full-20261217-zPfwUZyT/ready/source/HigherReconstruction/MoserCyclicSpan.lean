
import HigherReconstruction.MoserCyclicComplete
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k] (w : X → ℕ)

def seriesComms : Submodule k (Series k X) :=
  Submodule.span k {a | ∃ x y : Words (k:=k) w, a = times x.val y.val - times y.val x.val}

def genuineComms : Submodule k (Words (k:=k) w) :=
  (seriesComms w).comap (wordModule w).subtype

theorem word_le_series : wordComms k w ≤ seriesComms w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  let a : Words (k:=k) w := ⟨put (wt w u) (word k u),put_graded (word_mem w u rfl)⟩
  let b : Words (k:=k) w := ⟨put (wt w v) (word k v),put_graded (word_mem w v rfl)⟩
  apply Submodule.subset_span
  refine ⟨a,b,?_⟩
  dsimp only [a,b]
  rw [times_put,times_put,cat_word,cat_word,wt_append,add_comm (wt w v) (wt w u)]
  funext n
  by_cases he : n = wt w u + wt w v <;> simp [put,Pi.single_apply,he]

theorem series_le_boundary : genuineComms (k:=k) w ≤ boundary w := by
  intro x hx
  apply (mem_boundary w x).mpr
  intro n
  let p : Series k X →ₗ[k] Cyc k X := (trace k X).comp (LinearMap.proj n)
  have H : seriesComms w ≤ LinearMap.ker p := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,v,rfl⟩
    apply LinearMap.mem_ker.mpr
    change trace k X (times u.val v.val n - times v.val u.val n) = 0
    rw [map_sub,trace_times,sub_self]
  exact LinearMap.mem_ker.mp (H hx)

theorem closure_true_comms :
    @closure _ (wordsTopology (k:=k) w) (genuineComms (k:=k) w : Set (Words (k:=k) w)) =
      @closure _ (wordsTopology (k:=k) w) (finiteComms (k:=k) w : Set (Words (k:=k) w)) := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology w
  rw [closure_finiteComms]
  apply Set.Subset.antisymm (closure_minimal (series_le_boundary w) (boundary_closed w))
  rw [← closure_finiteComms]
  exact closure_mono (fun _ hx => word_le_series w hx)

#print axioms closure_true_comms
end HigherReconstruction.Moser.CyclicComplete

