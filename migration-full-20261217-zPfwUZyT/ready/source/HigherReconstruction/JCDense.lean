import HigherReconstruction.JTTests

/-!
# Density of evaluation on any linear space of algebraic tests

There is no finite-dimensionality condition here. A linear functional
on a finite collection of test coordinates is continuous for the weak
topology, hence is itself evaluation at a single test.
-/
noncomputable section
namespace HigherReconstruction.PCDual
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.PCTensor
open scoped TensorProduct Classical
universe u
variable {k : Type u} [Field k] {V W X Y : Type u}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup X] [Module k X] [AddCommGroup Y] [Module k Y]
namespace Joint
namespace ChartTest

variable {A : Type u} [AddCommGroup A] [Module k A]
  {J : ℕ → Type u} [∀ n, AddCommGroup (J n)] [∀ n, Module k (J n)]

variable (U : Submodule k (Dual k A))

def ev : A →ₗ[k] Dual k U := (transpose U.subtype).comp (Module.Dual.eval k A)

theorem ev_at (a : A) (l : U) : ev U a l = l.val a := rfl

theorem dense_of_separated (E : A →ₗ[k] Dual k V)
    (sep : ∀ v, (∀ a, E a v=0) → v=0)
    (l : Dual k V) (t : Finset V) : ∃ a, ∀ v ∈ t, E a v=l v := by
  let b := Module.Free.chooseBasis k V
  obtain ⟨s,hs⟩ := Rect.finitely_controlled b t
  let p := (Rect.cut b s).comp E
  have h : Rect.cut b s l ∈ LinearMap.range p := by
    apply separates
    intro f hf
    have hc : @Continuous _ _ (weak k V) ⊥ (f.comp (Rect.cut b s)) := by
      letI := weak k V
      letI : TopologicalSpace (s → k) := ⊥
      letI : DiscreteTopology (s → k) := discreteTopology_bot _
      letI : TopologicalSpace k := ⊥
      exact (continuous_of_discreteTopology (f:=f)).comp (Rect.cut_continuous b s)
    obtain ⟨v,hv⟩ := continuous_eval_only (f.comp (Rect.cut b s)) hc
    have hv0 : v=0 := by
      apply sep;intro a
      exact (hv (E a)).symm.trans (hf (p a) ⟨a,rfl⟩)
    exact (hv l).trans (by rw [hv0,map_zero])
  obtain ⟨a,ha⟩ := h
  exact ⟨a,hs _ _ ha⟩

theorem dense (l : Dual k U) (t : Finset U) : ∃ a, ∀ v ∈ t, ev U a v=l v :=
  dense_of_separated (ev U) (fun _ h => Subtype.ext (LinearMap.ext h)) l t

#print axioms dense
end ChartTest
end Joint
end HigherReconstruction.PCDual
