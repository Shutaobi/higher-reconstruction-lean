import HigherReconstruction.ContactNormalizedBarUnitBoundary

/-! Fixed-degree multilinearity of a genuine adjacent merge in a normalized
tensor. Degrees enter only through the fixed scalar suspension sign. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar

open HigherReconstruction.ContactFormal.OddLaurent

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

abbrev wordML (k A : Type) [Field k] [Ring A] [Algebra k A] (n : ℕ) :
    MultilinearMap k (fun _ : Fin n => A) (Word k A n) :=
  (PiTensorProduct.tprod k).compLinearMap (fun _ => norm (k:=k) (A:=A))

def collapse {n : ℕ} (i : Fin n) (v : Fin (n+1) → A) : Fin n → A :=
  Function.update (keptWord i v Subtype.val) i (v i.castSucc * v i.succ)

theorem raw_signed_merge {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i : Fin n) :
    signedMerge (k:=k) d v i =
      parity k (pre d i + d i.castSucc - 1) • outerSlot 1 1 (wordML k A n (collapse i v)) := by
  rw [signedMerge,trim_apply,outerSlot_apply]
  rfl

theorem keep_inj {n : ℕ} (i j j' : Fin n) (h : j ≠ i) (h' : j' ≠ i)
    (e : (keep i j h).val = (keep i j' h').val) : j = j' := by
  have E := congrArg Fin.val e
  change (if j.val < i.val then j.val else j.val+1) =
    (if j'.val < i.val then j'.val else j'.val+1) at E
  apply Fin.ext
  split at E <;> split at E <;> omega

theorem collapse_at_left {n : ℕ} (i : Fin n) (v : Fin (n+1) → A) (a : A) :
    collapse i (Function.update v i.castSucc a) =
    Function.update (collapse i v) i (a * v i.succ) := by
  have h : i.succ ≠ i.castSucc := by
    intro e
    have E := congrArg Fin.val e
    change i.val+1 = i.val at E
    omega
  funext j
  by_cases e : j = i
  · subst j
    simp [collapse,Function.update_of_ne h]
  · rw [Function.update_of_ne e,collapse,Function.update_of_ne e,collapse,Function.update_of_ne e]
    simp only [keptWord,dif_neg e,Function.update_of_ne (keep i j e).property.1]

theorem collapse_at_right {n : ℕ} (i : Fin n) (v : Fin (n+1) → A) (a : A) :
    collapse i (Function.update v i.succ a) =
    Function.update (collapse i v) i (v i.castSucc * a) := by
  have h : i.castSucc ≠ i.succ := by
    intro e
    have E := congrArg Fin.val e
    change i.val = i.val+1 at E
    omega
  funext j
  by_cases e : j = i
  · subst j
    simp [collapse,Function.update_of_ne h]
  · rw [Function.update_of_ne e,collapse,Function.update_of_ne e,collapse,Function.update_of_ne e]
    simp only [keptWord,dif_neg e,Function.update_of_ne (keep i j e).property.2]

theorem collapse_at_far {n : ℕ} (i j : Fin n) (h : j ≠ i) (v : Fin (n+1) → A) (a : A) :
    collapse i (Function.update v (keep i j h).val a) = Function.update (collapse i v) j a := by
  let p := (keep i j h).val
  have h₁ : i.castSucc ≠ p := (keep i j h).property.1.symm
  have h₂ : i.succ ≠ p := (keep i j h).property.2.symm
  funext l
  by_cases e : l = i
  · subst l
    simp [collapse,Function.update_of_ne h.symm,Function.update_of_ne h₁,Function.update_of_ne h₂,p]
  by_cases f : l = j
  · subst l
    simp [collapse,keptWord,h]
  · have ep : (keep i l e).val ≠ p := fun ex => f (keep_inj i l j e h ex)
    rw [Function.update_of_ne f,collapse,Function.update_of_ne e,collapse,Function.update_of_ne e]
    simp only [keptWord,dif_neg e]
    exact Function.update_of_ne ep a v

def innerLinear {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i j : Fin n) :
    A →ₗ[k] Outer k A n :=
  parity k (pre d i + d i.castSucc - 1) •
    (outerSlot 1 1).comp ((wordML k A n).toLinearMap (collapse i v) j)

theorem innerLinear_apply {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i j : Fin n) (a : A) :
    innerLinear (k:=k) d v i j a = parity k (pre d i + d i.castSucc - 1) •
      outerSlot 1 1 (wordML k A n (Function.update (collapse i v) j a)) := rfl

theorem merge_sections {n : ℕ} (d : Fin (n+1) → ℤ) (v : Fin (n+1) → A) (i : Fin n) (p : Fin (n+1)) :
    ∃ L : A →ₗ[k] Outer k A n, ∀ a : A,
      signedMerge (k:=k) d (Function.update v p a) i = L a := by
  by_cases hl : p = i.castSucc
  · subst p
    refine ⟨(innerLinear d v i i).comp (LinearMap.mulRight k (v i.succ)), fun a => ?_⟩
    rw [raw_signed_merge,collapse_at_left,LinearMap.comp_apply,innerLinear_apply,LinearMap.mulRight_apply]
  by_cases hr : p = i.succ
  · subst p
    refine ⟨(innerLinear d v i i).comp (LinearMap.mulLeft k (v i.castSucc)), fun a => ?_⟩
    rw [raw_signed_merge,collapse_at_right,LinearMap.comp_apply,innerLinear_apply,LinearMap.mulLeft_apply]
  obtain ⟨j,h,E⟩ := keep_ex i p hl hr
  subst p
  refine ⟨innerLinear d v i j, fun a => ?_⟩
  rw [raw_signed_merge,collapse_at_far i j h,innerLinear_apply]

def finDecCanonical (n : ℕ) : DecidableEq (Fin n) := inferInstance

theorem update_fin_dec {T : Type} {n : ℕ} (dec : DecidableEq (Fin n)) (v : Fin n → T) (i : Fin n) (a : T) :
    @Function.update (Fin n) (fun _ => T) dec v i a = Function.update v i a := by
  have e : dec = (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [e]

def mergeML {n : ℕ} (d : Fin (n+1) → ℤ) (i : Fin n) :
    MultilinearMap k (fun _ : Fin (n+1) => A) (Outer k A n) where
  toFun v := signedMerge d v i
  map_update_add' v p x y := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change signedMerge (k:=k) d (Function.update v p (x+y)) i =
      signedMerge d (Function.update v p x) i + signedMerge d (Function.update v p y) i
    obtain ⟨L,h⟩ := merge_sections (k:=k) d v i p
    simp only [h,map_add]
  map_update_smul' v p c x := by
    rename_i D
    have hd : D = finDecCanonical (n+1) := Subsingleton.elim _ _
    subst D
    change signedMerge (k:=k) d (Function.update v p (c•x)) i =
      c • signedMerge d (Function.update v p x) i
    obtain ⟨L,h⟩ := merge_sections (k:=k) d v i p
    simp only [h,map_smul]

#print axioms collapse_at_left
#print axioms collapse_at_right
#print axioms collapse_at_far
#print axioms merge_sections
#print axioms mergeML
end HigherReconstruction.ContactFormal.NormalizedBar
