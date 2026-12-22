import HigherReconstruction.KWAtoms
/-! The selected one- and two-input rows of the source Tw table.
Higher components of that very rectification are not modified or
used in this local extraction. -/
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

variable {L : Layout O N} {H : Incidence A O}
variable (m : Ops k A) (δ : Fin 4 → Mat k A N) (higher : Ops k (Letter L H))

def twisted : Ops k (Letter L H)
  | [] => 0
  | [a] => emit L H a.i a.j (diff m (δ a.i) (δ a.j) (atom a.r a.s a.a))
  | [a,b] => if a.j = b.i then
      emit L H a.i b.j (comp m (δ a.i) (δ a.j) (δ b.j)
        (atom a.r a.s a.a) (atom b.r b.s b.a))
    else 0
  | w => higher w

theorem one {i j : Fin 4} {x : Mat k A N} (tx : L.Typed H i j x) :
    unary (twisted m δ higher) (emit L H i j x) =
      emit L H i j (diff m (δ i) (δ j) x) := by
  obtain ⟨l,hl⟩ := unary_lin m (δ i) (δ j)
  rw [← hl x]
  apply on_atoms tx ((unary (twisted m δ higher)).comp (emit L H i j))
    ((emit L H i j).comp l)
  intro r s a ha
  rw [LinearMap.comp_apply,emit_atom ha,unary_single,LinearMap.comp_apply,hl]
  rfl

theorem two {i j p : Fin 4} {x y : Mat k A N} (tx : L.Typed H i j x) (ty : L.Typed H j p y) :
    Rectifier.pair (twisted m δ higher) (emit L H i j x) (emit L H j p y) =
      emit L H i p (comp m (δ i) (δ j) (δ p) x y) := by
  obtain ⟨l,hl⟩ := left_lin m (δ i) (δ j) (δ p) y
  change ∀ z, l z = comp m (δ i) (δ j) (δ p) z y at hl
  rw [← hl x]
  apply on_atoms tx (((Rectifier.pair (twisted m δ higher)).flip (emit L H j p y)).comp
    (emit L H i j)) ((emit L H i p).comp l)
  intro r s a ha
  rw [LinearMap.comp_apply,LinearMap.flip_apply,LinearMap.comp_apply,hl]
  obtain ⟨t,ht⟩ := right_lin m (δ i) (δ j) (δ p) (atom r s a)
  change ∀ z, t z = comp m (δ i) (δ j) (δ p) (atom r s a) z at ht
  rw [← ht y]
  apply on_atoms ty (((Rectifier.pair (twisted m δ higher)) (emit L H i j
    (atom r s a))).comp (emit L H j p)) ((emit L H i p).comp t)
  intro u v b hb
  rw [LinearMap.comp_apply,emit_atom ha,emit_atom hb,Rectifier.pair_single,
    LinearMap.comp_apply,ht]
  simp only [twisted,ite_true]

/-- Objectwise support of F₁ on the literal shifted matrix alphabet.
On the outputs, the cochain basis has ordinary degree n (not n−1). -/
structure MapRows {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj}
    (D : FourBases M X) (g : A → ℤ) where
  higher : Ops k (Letter L H)
  F : List (Letter L H) → Letters k D.Key
  chain : CoalChain (fun a : Letter L H => g a.a) D.g (twisted m δ higher) D.raw F
  typed : ∀ b z, z ∈ (F [b]).support → z.1.1 = b.i ∧ z.1.2.1 = b.j
  grade : ∀ b z, z ∈ (F [b]).support → D.g z = g b.a

namespace MapRows
variable {M : Category.{u,u,v} k} {X : Fin 4 → M.Obj} {D : FourBases M X}
    {g : A → ℤ} {m : Ops k A} {δ : Fin 4 → Mat k A N}
    (R : MapRows (L:=L) (H:=H) m δ D g)

def render : D.Rendered (Letter L H) where
  g := fun a => g a.a
  src := twisted m δ R.higher
  F := R.F
  chain := R.chain

theorem placed {i j : Fin 4} {x : Mat k A N} (tx : L.Typed H i j x)
    (gx : IsGrade g (fun _ => 0) (fun _ => 0) (-1) x) :
    D.supported i j 0 (unary R.F (emit L H i j x)) := by
  intro z hz
  by_contra not_here
  apply (Finsupp.mem_support_iff.mp hz)
  rw [expand x]
  simp only [map_sum,map_smul,Finsupp.finset_sum_apply,Finsupp.smul_apply]
  refine Finset.sum_eq_zero (fun r _ => Finset.sum_eq_zero
    (fun s _ => Finset.sum_eq_zero (fun a ha => ?_)))
  have h : admissible L H i j r s a := tx r s a ha
  rw [emit_atom h,unary_single]
  let b : Letter L H := ⟨i,j,r,s,a,h⟩
  have e : R.F [b] z = 0 := by
    apply Finsupp.notMem_support_iff.mp
    intro e
    obtain ⟨u,v⟩ := R.typed b z e
    have q : z.1.2.2 - 1 = (-1:ℤ) := (R.grade b z e).trans (by
      change g a = -1
      simpa using gx r s a ha)
    exact not_here (Prod.ext u (Prod.ext v (show z.1.2.2 = 0 by omega)))
  exact smul_eq_zero_of_right _ e

#print axioms render
#print axioms placed
end MapRows
#print axioms twisted
#print axioms one
#print axioms two
#print axioms MapRows
end ActiveRows
end HigherReconstruction.ContactDescent.Small.SelectedCells
end
