
import HigherReconstruction.MoserCyclicComplete
import HigherReconstruction.MoserHomogeneous
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology
open scoped Classical
universe u
variable {k X : Type u} [Field k] (w : X → ℕ)

def fixedComms (n : ℕ) : Submodule k (Poly k X) :=
  Submodule.span k {p | ∃ u v : List X, wt w (u++v) = n ∧ p = word k (u++v) - word k (v++u)}

theorem fixed_le (n : ℕ) : fixedComms (k:=k) w n ≤ comm k X ⊓ homogeneous k w n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,h,rfl⟩
  refine ⟨Submodule.subset_span ⟨u,v,rfl⟩,(homogeneous k w n).sub_mem (word_mem w _ h) ?_⟩
  apply word_mem
  rwa [wt_append,add_comm,← wt_append]

theorem project_comm (n : ℕ) : (comm k X).map (selectWt k w n) ≤ fixedComms (k:=k) w n := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨u,v,rfl⟩
  change selectWt k w n (word k (u++v) - word k (v++u)) ∈ fixedComms w n
  have h : wt w (v++u) = wt w (u++v) := by rw [wt_append,wt_append,add_comm]
  rw [map_sub,selectWt_word,selectWt_word,h]
  by_cases hn : wt w (u++v)=n
  · rw [if_pos hn,if_pos hn]
    exact Submodule.subset_span ⟨u,v,hn,rfl⟩
  · rw [if_neg hn,if_neg hn,sub_self]
    exact Submodule.zero_mem _

theorem fixed_comm_eq (n : ℕ) : fixedComms (k:=k) w n = comm k X ⊓ homogeneous k w n := by
  apply le_antisymm (fixed_le w n)
  intro p hp
  exact project_comm w n ⟨p,hp.1,selectWt_id hp.2⟩

theorem fixed_comm_kernel (n : ℕ) :
    (fixedComms (k:=k) w n).comap (homogeneous k w n).subtype = LinearMap.ker (tracePiece w n) := by
  ext x
  change x.val ∈ fixedComms w n ↔ trace k X x.val = 0
  rw [fixed_comm_eq,Submodule.mem_inf]
  exact ⟨fun h => (Submodule.Quotient.mk_eq_zero _).mpr h.1,
    fun h => ⟨(Submodule.Quotient.mk_eq_zero _).mp h,x.property⟩⟩

theorem fixed_comm_closed (n : ℕ) :
    @closure _ ⊥ ((fixedComms (k:=k) w n).comap (homogeneous k w n).subtype : Set (Piece (k:=k) w n)) =
      (LinearMap.ker (tracePiece (k:=k) w n) : Set (Piece (k:=k) w n)) := by
  letI : TopologicalSpace (Piece (k:=k) w n) := ⊥
  letI : DiscreteTopology (Piece (k:=k) w n) := discreteTopology_bot _
  rw [fixed_comm_kernel]
  exact (isClosed_discrete _).closure_eq

def embedNeck (n : ℕ) : Neck (k:=k) w n →ₗ[k] Cyc k X :=
  (LinearMap.ker (tracePiece w n)).liftQ (tracePiece w n) (le_refl _)

theorem embedNeck_inj (n : ℕ) : Function.Injective (embedNeck (k:=k) w n) := by
  have h (x : Neck (k:=k) w n) (hx : embedNeck w n x = 0) : x = 0 := by
    obtain ⟨x,rfl⟩ := (LinearMap.ker (tracePiece w n)).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero _).mpr (LinearMap.mem_ker.mpr hx)
  intro x y e
  exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,e,sub_self]))

theorem read_piece_compare (x : Words (k:=k) w) (n : ℕ) :
    embedNeck w n ((cyclicRead w x) n) = trace k X (x.val n) := rfl

#print axioms fixed_comm_closed
#print axioms read_piece_compare
end HigherReconstruction.Moser.CyclicComplete

