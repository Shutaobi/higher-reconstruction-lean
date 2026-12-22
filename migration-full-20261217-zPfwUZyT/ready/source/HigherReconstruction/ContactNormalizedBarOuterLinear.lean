import HigherReconstruction.ContactNormalizedBarMultilinear

/-! Ordinary multilinearity of both outer faces and of the complete
signed boundary on each fixed vector of internal degrees. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

theorem delete_update_at {T : Type} {n : ℕ} (v : Fin (n+1) → T) (p : Fin (n+1)) (a : T) :
    deleteLetter (Function.update v p a) p = deleteLetter v p := by
  funext i
  exact Function.update_of_ne (Fin.succAbove_ne p i) a v

theorem delete_update_kept {T : Type} {n : ℕ} (v : Fin (n+1) → T) (p : Fin (n+1)) (i : Fin n) (a : T) :
    deleteLetter (Function.update v (p.succAbove i) a) p =
      Function.update (deleteLetter v p) i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [deleteLetter]
  · simp only [deleteLetter,Function.comp_apply,Function.update_of_ne h,
      Function.update_of_ne (fun e => h (Fin.succAbove_right_injective e))]

def endLeftSection {n : ℕ} (w : Word k A n) : A →ₗ[k] Outer k A n :=
  (TensorProduct.mk k A (Word k A n ⊗[k] A)).flip (w ⊗ₜ[k] (1:A))

def endRightSection {n : ℕ} (w : Word k A n) : A →ₗ[k] Outer k A n :=
  (TensorProduct.mk k A (Word k A n ⊗[k] A) 1).comp (TensorProduct.mk k (Word k A n) A w)

theorem left_sections {n : ℕ} (v : Fin (n+1) → A) (p : Fin (n+1)) :
    ∃ L : A →ₗ[k] Outer k A n, ∀ a : A, leftEnd (k:=k) (Function.update v p a) = L a := by
  by_cases hp : p = 0
  · subst p
    refine ⟨endLeftSection (letterTensor (deleteLetter v 0)), fun a => ?_⟩
    rw [leftEnd,Function.update_self,delete_update_at]
    rfl
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hp
  subst p
  refine ⟨(outerSlot (v 0) 1).comp ((wordML k A n).toLinearMap (deleteLetter v 0) j), fun a => ?_⟩
  rw [leftEnd,Function.update_of_ne (Ne.symm hp),delete_update_kept]
  rfl

def rightSign {n : ℕ} (d : Fin (n+1) → ℤ) : k :=
  parity k ((d (Fin.last n)-1) * (∑ j : Fin n, (d j.castSucc - 1)))

theorem right_sections {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (p : Fin (n+1)) :
    ∃ L : A →ₗ[k] Outer k A n, ∀ a : A, rightEnd (k:=k) d (Function.update v p a) = L a := by
  by_cases hp : p = Fin.last n
  · subst p
    refine ⟨rightSign (k:=k) d • endRightSection (letterTensor (deleteLetter v (Fin.last n))), fun a => ?_⟩
    rw [rightEnd,Function.update_self,delete_update_at]
    rfl
  obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq hp
  subst p
  refine ⟨rightSign (k:=k) d • (outerSlot 1 (v (Fin.last n))).comp
      ((wordML k A n).toLinearMap (deleteLetter v (Fin.last n)) j), fun a => ?_⟩
  rw [rightEnd,Function.update_of_ne (Ne.symm hp),delete_update_kept]
  rfl

def leftML {n : ℕ} : MultilinearMap k (fun _ : Fin (n+1) => A) (Outer k A n) where
  toFun v := leftEnd v
  map_update_add' v i x y := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change leftEnd (k:=k) (Function.update v i (x+y)) =
      leftEnd (Function.update v i x) + leftEnd (Function.update v i y)
    obtain ⟨L,E⟩ := left_sections (k:=k) v i
    simp only [E,map_add]
  map_update_smul' v i c x := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change leftEnd (k:=k) (Function.update v i (c•x)) = c•leftEnd (Function.update v i x)
    obtain ⟨L,E⟩ := left_sections (k:=k) v i
    simp only [E,map_smul]

def rightML {n : ℕ} (d : Fin (n+1) → ℤ) :
    MultilinearMap k (fun _ : Fin (n+1) => A) (Outer k A n) where
  toFun v := rightEnd d v
  map_update_add' v i x y := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change rightEnd (k:=k) d (Function.update v i (x+y)) =
      rightEnd d (Function.update v i x) + rightEnd d (Function.update v i y)
    obtain ⟨L,E⟩ := right_sections (k:=k) d v i
    simp only [E,map_add]
  map_update_smul' v i c x := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change rightEnd (k:=k) d (Function.update v i (c•x)) = c•rightEnd d (Function.update v i x)
    obtain ⟨L,E⟩ := right_sections (k:=k) d v i
    simp only [E,map_smul]

def boundaryML {n : ℕ} (d : Fin (n+1) → ℤ) :
    MultilinearMap k (fun _ : Fin (n+1) => A) (Outer k A n) :=
  (∑ i : Fin n, mergeML d i) + (leftML - rightML d)

theorem boundaryML_apply {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) :
    boundaryML (k:=k) d v = boundary d v := by
  simp only [boundaryML,MultilinearMap.add_apply,MultilinearMap.sub_apply,
    MultilinearMap.sum_apply]
  rfl

#print axioms left_sections
#print axioms right_sections
#print axioms boundaryML_apply
end HigherReconstruction.ContactFormal.NormalizedBar
