import HigherReconstruction.DiagonalGradedWords

/-! # Finite homogeneous decompositions and functoriality for exterior words -/
namespace HigherReconstruction.DiagonalWord
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators DiagonalWeights
variable {A : Type*} [CommRing A] {V : Type*} [AddCommGroup V] [Module (Periodic A) V]
  {U : ℤ → V → Prop} {n m : ℤ} {x y : Ext (Periodic A) V} {r s : ℕ}

theorem Form.letter {v : V} (h : U n v) :
    Form U n (ExteriorAlgebra.ι (Periodic A) v) := by
  simpa only [add_zero,mul_one] using Form.wedge h (Form.one (A := A) U)

theorem Form.map {C W : Type*} [CommRing C] [AddCommGroup W] [Module (Periodic C) W]
    {U' : ℤ → W → Prop} (f : Periodic A →+* Periodic C) (g : V →ₛₗ[f] W)
    (hf : ∀ {n t}, Mono n t → Mono n (f t))
    (hg : ∀ {n v}, U n v → Form U' n (ExteriorAlgebra.ι (Periodic C) (g v)))
    (h : Form U n x) : Form U' n (SemilinearExterior.map f g x) := by
  obtain ⟨r,h⟩ := h
  induction h with
  | one => rw [map_one]; exact one _
  | zero => rw [map_zero]; exact zero _ _
  | add _ _ h k => rw [map_add]; exact h.add k
  | smul hc _ h => rw [SemilinearExterior.map_scalar]; exact smul (hf hc) h
  | wedge hv _ h => rw [map_mul,SemilinearExterior.map_ι]; exact (hg hv).mul h
  | more _ h => exact h

inductive Mix (U : ℤ → V → Prop) : Ext (Periodic A) V → Prop where
  | pure {n x} : Form U n x → Mix U x
  | add {x y} : Mix U x → Mix U y → Mix U (x+y)

theorem Mix.zero (U : ℤ → V → Prop) : Mix (A := A) U 0 := .pure (Form.zero U 0)

theorem Mix.mul (h : Mix U x) (k : Mix U y) : Mix U (x*y) := by
  induction h with
  | pure h =>
    induction k with
    | pure k => exact .pure (h.mul k)
    | add _ _ i j => rw [mul_add]; exact i.add j
  | add _ _ i j => rw [add_mul]; exact i.add j

theorem Mix.smul (c : Periodic A) (h : Mix U x) : Mix U (c • x) := by
  induction c using Finsupp.induction_linear with
  | zero => rw [zero_smul]; exact zero _
  | add _ _ i j => rw [add_smul]; exact i.add j
  | single q a =>
    change Mix U (AddMonoidAlgebra.single q a • x)
    induction h with
    | pure h => exact .pure (.smul (Mono.single a q rfl) h)
    | add _ _ i j => rw [smul_add]; exact i.add j

theorem Mix.sum {J : Type*} [Fintype J] (f : J → Ext (Periodic A) V)
    (h : ∀ j, Mix U (f j)) : Mix U (∑ j, f j) := by
  classical
  suffices ∀ s : Finset J, Mix U (∑ j ∈ s, f j) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem Mix.expand (h : ∀ v, Mix U (ExteriorAlgebra.ι (Periodic A) v))
    (x : Ext (Periodic A) V) : Mix U x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [Algebra.algebraMap_eq_smul_one]; exact smul _ (.pure (.one _))
  | add _ _ i j => exact i.add j
  | ι_mul _ v i => exact (h v).mul i

#print axioms Form.map
#print axioms Mix.expand
end
end HigherReconstruction.DiagonalWord
