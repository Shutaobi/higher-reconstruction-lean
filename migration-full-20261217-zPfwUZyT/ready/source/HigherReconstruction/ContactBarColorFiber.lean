import HigherReconstruction.ContactNormalizedBarWords

/-! The factorial divisor in the actual normalized bar shuffle counts
the labelled permutations fixing a color word, not all permutations.
This is valid with repeated exterior colors and in arity zero. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.BarAdjacent
open Finset

variable {J C : Type} [Fintype J] [Fintype C] [DecidableEq C]

abbrev Fiber (v : J → C) (c : C) := {j : J // v j = c}
abbrev Preserving (v : J → C) := {p : Equiv.Perm J // ∀ j, v (p j) = v j}

def restrictFiber (v : J → C) (p : Preserving v) (c : C) : Equiv.Perm (Fiber v c) where
  toFun j := ⟨p.1 j, (p.2 j).trans j.2⟩
  invFun j := ⟨p.1.symm j, by
    have h := (p.2 (p.1.symm j.1)).symm
    rwa [Equiv.apply_symm_apply, j.2] at h⟩
  left_inv j := Subtype.ext (p.1.symm_apply_apply j.1)
  right_inv j := Subtype.ext (p.1.apply_symm_apply j.1)

def assemble (v : J → C) (p : ∀ c, Equiv.Perm (Fiber v c)) : Preserving v :=
  ⟨{
    toFun j := p (v j) ⟨j,rfl⟩
    invFun j := (p (v j)).symm ⟨j,rfl⟩
    left_inv j := by
      let x : Fiber v (v j) := ⟨j,rfl⟩
      let y := p (v j) x
      change (↑((p (v y.val)).symm ⟨y.val,rfl⟩) : J) = j
      have h (c : C) (hc : v y.val = c) :
          (↑((p c).symm ⟨y.val,hc⟩) : J) = j := by
        have hc' : v j = c := y.property.symm.trans hc
        cases hc'
        exact congrArg Subtype.val ((p (v j)).symm_apply_apply x)
      exact h _ rfl
    right_inv j := by
      let x : Fiber v (v j) := ⟨j,rfl⟩
      let y := (p (v j)).symm x
      change (↑((p (v y.val)) ⟨y.val,rfl⟩) : J) = j
      have h (c : C) (hc : v y.val = c) :
          (↑((p c) ⟨y.val,hc⟩) : J) = j := by
        have hc' : v j = c := y.property.symm.trans hc
        cases hc'
        exact congrArg Subtype.val ((p (v j)).apply_symm_apply x)
      exact h _ rfl
  }, fun j => (p (v j) ⟨j,rfl⟩).property⟩

def colorEquiv (v : J → C) : Preserving v ≃ (∀ c, Equiv.Perm (Fiber v c)) where
  toFun := restrictFiber v
  invFun := assemble v
  left_inv p := by
    apply Subtype.ext
    ext j
    rfl
  right_inv p := by
    funext c
    ext j
    change (↑(p (v j.val) ⟨j.val,rfl⟩) : J) = ↑(p c j)
    have h (b : C) (hb : v j.val = b) :
        (↑(p (v j.val) ⟨j.val,rfl⟩) : J) = ↑(p b ⟨j.val,hb⟩) := by
      subst b
      rfl
    exact h c j.property

theorem preserving_card (v : J → C) [Fintype (Preserving v)] :
    Fintype.card (Preserving v) = ∏ c : C, (countColor v c).factorial := by
  classical
  rw [Fintype.card_congr (colorEquiv v), Fintype.card_pi]
  apply prod_congr rfl
  intro c _
  rw [Fintype.card_perm]
  congr 1
  exact Fintype.card_of_subtype (univ.filter fun j => v j = c) (by simp)

#print axioms preserving_card
end HigherReconstruction.ContactFormal.BarAdjacent
