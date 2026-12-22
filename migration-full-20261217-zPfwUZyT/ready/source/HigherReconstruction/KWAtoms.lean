import HigherReconstruction.KWLinear
/-! Only active typed slots enter the actual source alphabet.
Linear extension here is justified by an expansion of a padded matrix
into its genuine active incidence coordinates. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells
open BarTriangular BarVariation BarCoderivation HHBarMap
open PointRecovery.Morita DiagonalEnriched DiagonalTower
open scoped Classical
universe u v w z a
variable {k : Type u} [Field k] {A : Type w} {O : Type z} {N : ℕ}
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 155000
set_option maxRecDepth 5100
namespace ActiveRows

def atom (r s : Fin N) (a : A) : Mat k A N :=
  fun p q => if r = p then if s = q then Finsupp.single a 1 else 0 else 0

def admissible (L : Layout O N) (H : Incidence A O)
    (i j : Fin 4) (r s : Fin N) (a : A) : Prop :=
  r ∈ L.active i ∧ s ∈ L.active j ∧ H.source a = L.atSlot i r ∧ H.target a = L.atSlot j s

structure Letter (L : Layout O N) (H : Incidence A O) where
  i : Fin 4
  j : Fin 4
  r : Fin N
  s : Fin N
  a : A
  ok : admissible L H i j r s a

variable (L : Layout O N) (H : Incidence A O)
def gate (i j : Fin 4) (r s : Fin N) (a : A) : Letters k (Letter L H) :=
  if h : admissible L H i j r s a then Finsupp.single ⟨i,j,r,s,a,h⟩ 1 else 0

def emit (i j : Fin 4) : Mat k A N →ₗ[k] Letters k (Letter L H) :=
  ∑ r : Fin N, ∑ s : Fin N, (Finsupp.linearCombination k (gate L H i j r s)).comp
    (entry r s)

variable {L H}
theorem emit_atom {i j : Fin 4} {r s : Fin N} {a : A}
    (h : admissible L H i j r s a) :
    emit (k:=k) L H i j (atom r s a) = Finsupp.single ⟨i,j,r,s,a,h⟩ 1 := by
  simp only [emit,LinearMap.sum_apply,LinearMap.comp_apply]
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · change Finsupp.linearCombination k _ (atom (k:=k) r s a r s) = _
    simp only [atom,ite_true,Finsupp.linearCombination_single,one_smul,gate,dif_pos h]
  · intro t _ ht
    change Finsupp.linearCombination k _ (atom (k:=k) r s a r t) = _
    rw [show atom (k:=k) r s a r t = 0 by simp [atom,Ne.symm ht],map_zero]
  · intro t _ ht
    apply Finset.sum_eq_zero
    intro u _
    change Finsupp.linearCombination k _ (atom (k:=k) r s a t u) = _
    rw [show atom (k:=k) r s a t u = 0 by simp [atom,Ne.symm ht],map_zero]

theorem expand (x : Mat k A N) :
    x = ∑ r : Fin N, ∑ s : Fin N, ∑ a ∈ (x r s).support, x r s a • atom (k:=k) r s a := by
  funext i j
  simp only [Finset.sum_apply,Pi.smul_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · ext b
    simp [atom,Finsupp.finset_sum_apply,Finsupp.single_apply,Finsupp.mem_support_iff]
  · intro t _ ht
    simp [atom,ht]
  · intro t _ ht
    simp [atom,ht]

theorem on_atoms {V : Type*} [AddCommGroup V] [Module k V] {i j : Fin 4}
    {x : Mat k A N} (typed : L.Typed H i j x) (f g : Mat k A N →ₗ[k] V)
    (e : ∀ r s a, admissible L H i j r s a → f (atom r s a) = g (atom r s a)) :
    f x = g x := by
  rw [expand x]
  simp only [map_sum,map_smul]
  refine Finset.sum_congr rfl (fun r _ => Finset.sum_congr rfl
    (fun s _ => Finset.sum_congr rfl (fun a h => ?_)))
  rw [e _ _ _ (typed r s a h)]

#print axioms atom
#print axioms admissible
#print axioms Letter
#print axioms gate
#print axioms emit
#print axioms emit_atom
#print axioms expand
#print axioms on_atoms
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
