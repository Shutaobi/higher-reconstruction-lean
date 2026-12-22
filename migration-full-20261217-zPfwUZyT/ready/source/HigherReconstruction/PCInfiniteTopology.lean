import HigherReconstruction.PCInfinite
import HigherReconstruction.PCTopology

/-!
# Pseudocompactness of the negative control

The infinite coefficient module here is an actual product of countably
many copies of the field, with its product topology and finite-dimensional
discrete truncations. The singleton spikes witness non-finiteness over k.
-/
noncomputable section
namespace HigherReconstruction.PCTensor.Infinite
open HigherReconstruction.CompletedBarBirthLimit
universe u
variable (k : Type u) [Field k]

def ordinaryTopology : TopologicalSpace (V k) := by
  letI : TopologicalSpace k := ⊥
  exact inferInstanceAs (TopologicalSpace (ℕ → k))

theorem product_topology : (chart k).basis.topology = ordinaryTopology k := by
  letI : TopologicalSpace k := ⊥
  letI : DiscreteTopology k := discreteTopology_bot _
  apply le_antisymm
  · intro s hs
    letI := (chart k).basis.topology
    have hc : @Continuous (V k) (ℕ → k) (chart k).basis.topology (ordinaryTopology k) id := by
      apply continuous_pi
      intro i
      rw [continuous_def]
      intro U _ x hx
      refine ⟨i+1,fun y hy => ?_⟩
      have he : (chart k).cut (i+1) (y-x) = 0 := hy
      have hi : y i - x i = 0 := congrFun he ⟨i,Nat.lt_succ_self i⟩
      change y i ∈ U
      rw [sub_eq_zero.mp hi]
      exact hx
    exact (continuous_def.mp hc) s hs
  · intro s hs
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    obtain ⟨n,hn⟩ := hs x hx
    let B (i : Fin n) : Set (V k) := {y | y i.val = x i.val}
    have hb (i : Fin n) : IsOpen (B i) := by
      have hc : Continuous (fun y : ℕ → k => y i.val) := continuous_apply i.val
      exact (isOpen_discrete {x i.val}).preimage hc
    refine ⟨⋂ i, B i,?_,isOpen_iInter_of_finite hb,Set.mem_iInter.mpr fun _ => rfl⟩
    intro y hy
    apply hn
    apply LinearMap.mem_ker.mpr
    exact funext fun i => sub_eq_zero.mpr (show y i.val = x i.val from Set.mem_iInter.mp hy i)

abbrev Truncations := sequences (k:=k) (Y:=Stage k) (chart k).step

theorem stable (x : Truncations k) {n m : ℕ} (h : n ≤ m) (i : Fin n) :
    x.val m ⟨i.val,i.isLt.trans_le h⟩ = x.val n i := by
  induction h with
  | refl => rfl
  | @step m hm ih =>
    exact (congrFun (x.property m) ⟨i.val,i.isLt.trans_le hm⟩).trans ih

def vectorEquiv : V k ≃ₗ[k] Truncations k where
  toFun x := ⟨fun n => (chart k).cut n x,fun n => (chart k).natural n x⟩
  invFun x i := x.val (i+1) ⟨i,Nat.lt_succ_self i⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (funext fun n => funext fun i =>
    (stable k x (show i.val+1 ≤ n from i.isLt) ⟨i.val,Nat.lt_succ_self i.val⟩).symm)
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

theorem true_limit : (chart k).basis.topology =
    pointTopology (fun x : V k => (vectorEquiv k x).val) :=
  (chart k).topology_eq

theorem not_finite_module : ¬ Module.Finite k (V k) := by
  intro h
  exact @not_finite ℕ inferInstance (Pi.linearIndependent_single_one ℕ k).finite

#print axioms product_topology
#print axioms vectorEquiv
#print axioms true_limit
#print axioms not_finite_module
end HigherReconstruction.PCTensor.Infinite

