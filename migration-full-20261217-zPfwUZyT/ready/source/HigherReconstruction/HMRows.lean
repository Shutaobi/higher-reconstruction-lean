import HigherReconstruction.D5GeoMOVRelabel

/-!
# The three long-arm vertices are distinguished by projected row dimensions
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry
universe u
variable {K P W : Type u} [Field K] [Ring P] [Algebra K P] [Ring W] [Algebra K W]
set_option maxHeartbeats 1400000



namespace Moment.MOV
variable {D : Diagram (0 : Weyl.Vec K) P} {σ : Equiv.Perm V}

def sizes : V → ℕ := ![8,14,18,10,10]

theorem row_size [Module.Finite K P] (h : Hilbert D) (one : ∑ i, D.E i=1) (i : V) :
    Module.finrank K (row D i) = sizes i := by
  rw [row_sum D one,matrix h]
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_one]
  fin_cases i <;> rfl

def relabel_row (α : P ≃ₐ[K] P) {i j : V} (e : α (D.E i) = D.E j) :
    row D i ≃ₗ[K] row D j where
  toFun x := ⟨α x.val,by
    change D.E j * α x.val = α x.val
    rw [←e,←map_mul,show D.E i * x.val=x.val from x.property]⟩
  invFun x := ⟨α.symm x.val,by
    change D.E i * α.symm x.val = α.symm x.val
    apply α.injective
    rw [map_mul,e,α.apply_symm_apply,show D.E j * x.val=x.val from x.property]⟩
  left_inv x := Subtype.ext (α.symm_apply_apply _)
  right_inv x := Subtype.ext (α.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add α x.val y.val)
  map_smul' r x := Subtype.ext (map_smul α r x.val)

def Arm (σ : Equiv.Perm V) : Prop :=
  σ 0=0 ∧ σ 1=1 ∧ σ 2=2 ∧ ((σ 3=3 ∧ σ 4=4) ∨ (σ 3=4 ∧ σ 4=3))

theorem read_arm (h : ∀ i, sizes (σ i)=sizes i) : Arm σ := by
  have h₁ : ∀ j : V, sizes j = sizes 0 → j=0 := by decide
  have h₂ : ∀ j : V, sizes j = sizes 1 → j=1 := by decide
  have h₃ : ∀ j : V, sizes j = sizes 2 → j=2 := by decide
  have h₄ : ∀ j : V, sizes j = sizes 3 → j=3 ∨ j=4 := by decide
  refine ⟨h₁ _ (h 0),h₂ _ (h 1),h₃ _ (h 2),?_⟩
  have n : σ 3 ≠ σ 4 := σ.injective.ne (by decide)
  rcases h₄ _ (h 3) with a|a <;> rcases h₄ (σ 4) (h 4) with b|b
  · exact (n (a.trans b.symm)).elim
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · exact (n (a.trans b.symm)).elim

theorem marked_arm [Module.Finite K P] (h : Hilbert D) (one : ∑ i, D.E i=1)
    (α : P ≃ₐ[K] P) (e : ∀ i, α (D.E i) = D.E (σ i)) : Arm σ := by
  apply read_arm
  intro i
  rw [←row_size h one,←row_size h one]
  exact (relabel_row α (e i)).finrank_eq.symm

#print axioms row_size
#print axioms relabel_row
#print axioms read_arm
#print axioms marked_arm
end Moment.MOV

end HigherReconstruction.D5Contact.Formal.Geometry

