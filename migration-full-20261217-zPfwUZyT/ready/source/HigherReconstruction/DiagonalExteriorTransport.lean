import HigherReconstruction.DiagonalExteriorMonomials

/-!
# Homogeneity under constant changes of exterior coordinates
-/

namespace HigherReconstruction.DiagonalExterior
noncomputable section
open FormalDiagonalHessian CompletedDiagonalOperators ExteriorCoordinates ExteriorFiniteBasis
open DiagonalWeights ExteriorSplit DiagonalMixed
variable {A I J : Type*} [CommRing A] [Fintype I] [Fintype J]

def Constant (L : (I → Periodic A) →ₗ[Periodic A] (J → Periodic A)) : Prop :=
  ∀ x, (∀ i, Mono 0 (x i)) → ∀ j, Mono 0 ((L x) j)

theorem insertFin_const (n : ℕ) : Constant (insertFin (Periodic A) n) := by
  intro x hx j
  refine Fin.cases ?_ (fun i => ?_) j
  · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) 0 x 0)
    rw [Fin.cons_zero]
    exact Mono.zero _
  · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) 0 x i.succ)
    rw [Fin.cons_succ]
    exact hx _

theorem axisFin_const (n : ℕ) (j : Fin (n+1)) : Mono 0 (axisFin (Periodic A) n j) := by
  refine Fin.cases ?_ (fun i => ?_) j
  · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) 1 0 0)
    rw [Fin.cons_zero]
    exact Mono.one
  · change Mono 0 (Fin.cons (α := fun _ : Fin (n+1) => Periodic A) 1 0 i.succ)
    rw [Fin.cons_succ]
    exact Mono.zero _

theorem fin_to_pi (n : ℕ)
    (L : (Fin n → Periodic A) →ₗ[Periodic A] (J → Periodic A)) (h : Constant L) (j : Idx n) :
    ExteriorAlgebra.map L (exteriorFinBasis (Periodic A) n j) ∈ extVec A J (-weight n j) := by
  induction n with
  | zero =>
    rw [expand_zero,map_one,weight,neg_zero]
    exact one_mem
  | succ n ih =>
    have h' := ih (L.comp (insertFin (Periodic A) n))
      (fun x hx => h _ (insertFin_const n x hx))
    have hold (j : Idx n) : ExteriorAlgebra.map L
        (ExteriorAlgebra.map (insertFin (Periodic A) n) (exteriorFinBasis (Periodic A) n j)) ∈
        extVec A J (-weight n j) := by
      rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map]
      exact h' j
    rcases j with j|j
    · rw [expand_old]
      exact hold j
    · rw [expand_new,map_mul,ExteriorAlgebra.map_apply_ι]
      change _ ∈ extVec A J (-(weight n j + 1))
      rw [show -(weight n j+1)= -weight n j + (-1) by omega]
      exact degree_on_vectors _ _ (wedge_wt _ (h _ (axisFin_const n))) _ _ (hold j)

theorem pi_to_pi (L : (I → Periodic A) →ₗ[Periodic A] (J → Periodic A))
    (h : Constant L) (n : ℤ) (x : Ext (Periodic A) (I → Periodic A)) (hx : x ∈ extVec A I n) :
    ExteriorAlgebra.map L x ∈ extVec A J n := by
  let e := piCongr (Periodic A) (Fintype.equivFin I).symm
  have h' := fin_to_pi (Fintype.card I) (L.comp e.toLinearMap)
    (fun v hv => h _ (fun i => hv (Fintype.equivFin I i))) (J := J)
  let f := (ExteriorAlgebra.map L).toLinearMap
  have hf : rect (exteriorPiBasis (Periodic A) I) (weight _)
      (exteriorPiBasis (Periodic A) J) (weight _) 0 f := by
    intro i j
    have hj := h' j i
    rw [← ExteriorAlgebra.map_comp_map,AlgHom.comp_apply] at hj
    rw [zero_add,show weight (Fintype.card J) i - weight (Fintype.card I) j =
      -weight (Fintype.card I) j + weight (Fintype.card J) i by omega]
    simp only [exteriorPiBasis,Module.Basis.map_apply]
    exact hj
  have hm := (vector_iff _ _ _ _ 0 f).mpr hf n x hx
  rwa [add_zero] at hm

#print axioms fin_to_pi
#print axioms pi_to_pi
end
end HigherReconstruction.DiagonalExterior
