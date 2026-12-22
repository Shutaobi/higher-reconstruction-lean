
import HigherReconstruction.MoserJetCyclicQuotient
import HigherReconstruction.PCTopology
import Mathlib.Topology.Separation.Basic
noncomputable section
namespace HigherReconstruction.Moser.CyclicComplete
open InverseLimit PCTensor Topology Filter
open scoped Classical
universe u
variable {k X : Type u} [Field k] (w : X → ℕ)

def wordModule : Submodule k (Series k X) where
  carrier := {x | Graded w x}
  zero_mem' n := (homogeneous k w n).zero_mem
  add_mem' hx hy n := (homogeneous k w n).add_mem (hx n) (hy n)
  smul_mem' a _ hx n := (homogeneous k w n).smul_mem a (hx n)

abbrev Words := ↥(wordModule (k:=k) w)
abbrev Piece (n : ℕ) := ↥(homogeneous k w n)

def slot (n : ℕ) : Words (k:=k) w →ₗ[k] Piece (k:=k) w n :=
  ((LinearMap.proj n : Series k X →ₗ[k] Poly k X).comp (wordModule w).subtype).codRestrict
    (homogeneous k w n) (fun x => x.property n)

def tracePiece (n : ℕ) : Piece (k:=k) w n →ₗ[k] Cyc k X :=
  (trace k X).comp (homogeneous k w n).subtype

abbrev Neck (n : ℕ) := Piece (k:=k) w n ⧸ LinearMap.ker (tracePiece (k:=k) w n)

def neckProj (n : ℕ) : Piece (k:=k) w n →ₗ[k] Neck (k:=k) w n :=
  (LinearMap.ker (tracePiece w n)).mkQ

def cyclicRead : Words (k:=k) w →ₗ[k] (∀ n, Neck (k:=k) w n) :=
  LinearMap.pi fun n => (neckProj w n).comp (slot w n)

def boundary : Submodule k (Words (k:=k) w) := LinearMap.ker (cyclicRead w)

def finiteComms : Submodule k (Words (k:=k) w) :=
  (wordComms k w).comap (wordModule w).subtype

theorem mem_boundary (x : Words (k:=k) w) :
    x ∈ boundary w ↔ ∀ n, trace k X (x.val n) = 0 := by
  change cyclicRead w x = 0 ↔ _
  rw [funext_iff]
  refine forall_congr' fun n => ?_
  change (LinearMap.ker (tracePiece w n)).mkQ (slot w n x) = 0 ↔ _
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  rfl

theorem finite_le_boundary : finiteComms (k:=k) w ≤ boundary w := by
  intro x hx
  apply (mem_boundary w x).mpr
  intro n
  exact (Submodule.Quotient.mk_eq_zero _).mpr (wordComms_piece (show x.val ∈ wordComms k w from hx) n)

def wordsTopology : TopologicalSpace (Words (k:=k) w) :=
  pointTopology (fun x n => (slot w n x).val)

theorem boundary_closed : @IsClosed _ (wordsTopology (k:=k) w) (boundary (k:=k) w : Set (Words (k:=k) w)) := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology (k:=k) w
  letI : TopologicalSpace (Poly k X) := ⊥
  letI : DiscreteTopology (Poly k X) := discreteTopology_bot _
  letI : TopologicalSpace (Cyc k X) := ⊥
  letI : DiscreteTopology (Cyc k X) := discreteTopology_bot _
  have e : (boundary (k:=k) w : Set (Words (k:=k) w)) =
      ⋂ n : ℕ, {x | trace k X (x.val n) = 0} := by
    ext x
    rw [Set.mem_iInter]
    exact mem_boundary w x
  rw [e]
  apply isClosed_iInter
  intro n
  have ht : Continuous (fun x : Words (k:=k) w => trace k X (x.val n)) :=
    (continuous_of_discreteTopology (f:=trace k X)).comp (point_continuous (fun x : Words (k:=k) w => x.val) n)
  exact (isClosed_discrete ({0} : Set (Cyc k X))).preimage ht

theorem prefix_of_boundary (x : Words (k:=k) w) (h : x ∈ boundary w) (N : ℕ) :
    ∃ y ∈ finiteComms w, ∀ d < N, y.val d = x.val d := by
  have H : WeightApprox (wordComms k w) x.val := by
    apply approx_of_components
    intro d
    have hd : x.val d ∈ comm k X := (Submodule.Quotient.mk_eq_zero _).mp ((mem_boundary w x).mp h d)
    simpa only [selectWt_id (w:=w) (x.property d)] using selectWt_comm (w:=w) hd d
  obtain ⟨y,hy,e⟩ := H N
  exact ⟨⟨y,wordComms_graded hy⟩,hy,e⟩

theorem closure_finiteComms :
    @closure _ (wordsTopology (k:=k) w) (finiteComms (k:=k) w : Set (Words (k:=k) w)) =
      (boundary (k:=k) w : Set (Words (k:=k) w)) := by
  letI : TopologicalSpace (Words (k:=k) w) := wordsTopology (k:=k) w
  letI : TopologicalSpace (Poly k X) := ⊥
  apply Set.Subset.antisymm (closure_minimal (finite_le_boundary w) (boundary_closed w))
  intro x hx
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let p : Words (k:=k) w → (ℕ → Poly k X) := Subtype.val
  change U ∈ @nhds _ (TopologicalSpace.induced p inferInstance) x at hU
  rw [nhds_induced,Filter.mem_comap] at hU
  obtain ⟨V,hV,hsub⟩ := hU
  rw [nhds_pi,Filter.mem_pi'] at hV
  obtain ⟨a,t,ht,sub⟩ := hV
  obtain ⟨y,hy,e⟩ := prefix_of_boundary w x hx (a.sup id + 1)
  refine ⟨y,hsub (sub ?_),hy⟩
  intro i hi
  change i ∈ a at hi
  have hle : i ≤ a.sup id := Finset.le_sup (f:=id) hi
  change y.val i ∈ t i
  rw [e i (by omega)]
  exact mem_of_mem_nhds (ht i)

#print axioms mem_boundary
#print axioms closure_finiteComms
end HigherReconstruction.Moser.CyclicComplete

