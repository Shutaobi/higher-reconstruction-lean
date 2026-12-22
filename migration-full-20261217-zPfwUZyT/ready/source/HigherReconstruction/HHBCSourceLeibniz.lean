import HigherReconstruction.HHBCSourceOrdered
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Finset Collector TargetAction DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 160000
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W l r : ℕ}
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "P" => Sigma B
local notation "G" => V (k:=k) (I:=I) (W:=W) 1

def parityLetter : G →ₗ[k] G :=
  DirectSum.toModule k ℤ _ (fun p => Weight.χ k p • letter (k:=k) B p)

omit [Fintype I] in
theorem parityLetter_at (p : ℤ) (x : B p) :
    parityLetter (letter (k:=k) B p x) = Weight.χ k p • letter (k:=k) B p x :=
  DirectSum.toModule_lof k p x

def parityOrdered (m : ℕ) : T m →ₗ[k] T m :=
  PiTensorProduct.map (fun _ : Fin m => parityLetter)

private theorem chi_sum {M : Type} (s : Finset M) (d : M → ℤ) :
    Weight.χ k (∑ i ∈ s, d i) = ∏ i ∈ s, Weight.χ k (d i) := by
  induction s using Finset.induction_on with
  | empty => simp [Weight.χ]
  | @insert i s hi ih => rw [sum_insert hi,prod_insert hi,Weight.sign_sum,ih]

omit [Fintype I] in
theorem parityOrdered_at (x : Fin l → P) :
    parityOrdered l (packedTensor x) = Weight.χ k (∑ i, (x i).1) • packedTensor x := by
  rw [parityOrdered,packedTensor,TargetAction.pure,PiTensorProduct.map_tprod]
  simp only [parityLetter_at]
  rw [(PiTensorProduct.tprod k).map_smul_univ,← chi_sum (k:=k)]

private theorem cast_lt_nat (i : Fin l) (j : Fin r) : Fin.castAdd r i < Fin.natAdd l j := by
  change i.val < l+j.val
  omega

private theorem castLeft (l r : ℕ) : (l+1)+r=(l+r)+1 := by omega
private theorem castRight (l r : ℕ) : l+(r+1)=(l+r)+1 := by omega

def beforeL (l r : ℕ) (i : Fin (l+1)) : Fin ((l+r)+1) := finCongr (castLeft l r) (Fin.castAdd r i)
def afterL (l r : ℕ) (i : Fin r) : Fin ((l+r)+1) := finCongr (castLeft l r) (Fin.natAdd (l+1) i)
def beforeR (l r : ℕ) (i : Fin l) : Fin ((l+r)+1) := finCongr (castRight l r) (Fin.castAdd (r+1) i)
def afterR (l r : ℕ) (i : Fin (r+1)) : Fin ((l+r)+1) := finCongr (castRight l r) (Fin.natAdd l i)

private def eraseSecond {m : ℕ} (i j : Fin m) := i.succ.succAbove j

private theorem eraseSecond_left {m : ℕ} {i j : Fin m} (h : j ≤ i) : eraseSecond i j = j.castSucc := by
  rw [eraseSecond,Fin.succAbove_of_castSucc_lt]
  change j.val < i.val+1
  have e : j.val ≤ i.val := h
  omega

private theorem eraseSecond_right {m : ℕ} {i j : Fin m} (h : i < j) : eraseSecond i j = j.succ := by
  rw [eraseSecond,Fin.succAbove_of_le_castSucc]
  change i.val+1 ≤ j.val
  have e : i.val < j.val := h
  omega

theorem source_left_left (o : Weight.Labels I) (z : Fin ((l+r)+1) → P) (i : Fin l) :
    left (sourceWord o z (Fin.castAdd r i)) = sourceWord o (z ∘ beforeL l r) i := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [left,sourceWord]
    rfl
  · have e : Fin.castAdd r j ≠ Fin.castAdd r i := by
      intro e
      exact h (Fin.ext (congrArg (fun t : Fin (l+r) => t.val) e))
    simp only [left,sourceWord,if_neg h,if_neg e,Function.comp_apply]
    change z (eraseSecond (Fin.castAdd r i) (Fin.castAdd r j)) =
      z (beforeL l r (eraseSecond i j))
    by_cases q : j ≤ i
    · rw [eraseSecond_left q,eraseSecond_left (show Fin.castAdd r j ≤ Fin.castAdd r i from q)]
      rfl
    · have q' : i < j := lt_of_not_ge q
      rw [eraseSecond_right q',eraseSecond_right (show Fin.castAdd r i < Fin.castAdd r j from q')]
      rfl

theorem source_right_left (o : Weight.Labels I) (z : Fin ((l+r)+1) → P) (i : Fin l) :
    right (sourceWord o z (Fin.castAdd r i)) = z ∘ afterL l r := by
  funext j
  have h := cast_lt_nat i j
  simp only [right,sourceWord,if_neg h.ne.symm,Function.comp_apply]
  change z (eraseSecond (Fin.castAdd r i) (Fin.natAdd l j)) = z (afterL l r j)
  rw [eraseSecond_right h]
  apply congrArg z
  apply Fin.ext
  change l+j.val+1=l+1+j.val
  omega

theorem source_left_right (o : Weight.Labels I) (z : Fin ((l+r)+1) → P) (i : Fin r) :
    left (sourceWord o z (Fin.natAdd l i)) = z ∘ beforeR l r := by
  funext j
  have h := cast_lt_nat j i
  simp only [left,sourceWord,if_neg h.ne,Function.comp_apply]
  change z (eraseSecond (Fin.natAdd l i) (Fin.castAdd r j)) = z (beforeR l r j)
  rw [eraseSecond_left h.le]
  rfl

theorem source_right_right (o : Weight.Labels I) (z : Fin ((l+r)+1) → P) (i : Fin r) :
    right (sourceWord o z (Fin.natAdd l i)) = sourceWord o (z ∘ afterR l r) i := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [right,sourceWord,Function.comp_apply]
    apply congrArg₂ (binaryHead o)
    · rfl
    · apply congrArg z
      apply Fin.ext
      change l+i.val+1=l+(i.val+1)
      omega
  · have e : Fin.natAdd l j ≠ Fin.natAdd l i := by
      intro e
      apply h
      apply Fin.ext
      have eq := congrArg Fin.val e
      change l+j.val=l+i.val at eq
      omega
    simp only [right,sourceWord,if_neg h,if_neg e,Function.comp_apply]
    change z (eraseSecond (Fin.natAdd l i) (Fin.natAdd l j)) =
      z (afterR l r (eraseSecond i j))
    by_cases q : j ≤ i
    · have q₀ : Fin.natAdd l j ≤ Fin.natAdd l i := by
        change l+j.val ≤ l+i.val
        have e : j.val ≤ i.val := q
        omega
      rw [eraseSecond_left q,eraseSecond_left q₀]
      rfl
    · have q' : i < j := lt_of_not_ge q
      have q₀ : Fin.natAdd l i < Fin.natAdd l j := by
        change l+i.val < l+j.val
        have e : i.val < j.val := q'
        omega
      rw [eraseSecond_right q',eraseSecond_right q₀]
      apply congrArg z
      apply Fin.ext
      change l+j.val+1=l+(j.val+1)
      omega

private theorem prefix_left (d : Fin (l+r) → ℤ) (i : Fin l) :
    entrySign (k:=k) d (Fin.castAdd r i) = entrySign (left d) i := by
  have h₀ (j : Fin l) : Fin.castAdd r j < Fin.castAdd r i ↔ j < i := Iff.rfl
  have h₁ (j : Fin r) : ¬ Fin.natAdd l j < Fin.castAdd r i := (cast_lt_nat i j).not_gt
  rw [entrySign,entrySign,Finset.sum_filter,Finset.sum_filter,Fin.sum_univ_add]
  simp only [h₀,h₁,if_false,sum_const_zero,add_zero,Grid.Sym.Power.Slice.left]

private theorem prefix_right (d : Fin (l+r) → ℤ) (i : Fin r) :
    entrySign (k:=k) d (Fin.natAdd l i) =
      Weight.χ k (∑ j, left d j) * entrySign (right d) i := by
  have h₀ (j : Fin l) : Fin.castAdd r j < Fin.natAdd l i := cast_lt_nat j i
  have h₁ (j : Fin r) : Fin.natAdd l j < Fin.natAdd l i ↔ j < i := by
    change l+j.val < l+i.val ↔ j.val < i.val
    omega
  rw [entrySign,entrySign,Finset.sum_filter,Finset.sum_filter,Fin.sum_univ_add,Weight.sign_sum]
  simp only [h₀,if_true,h₁,Grid.Sym.Power.Slice.left,Grid.Sym.Power.Slice.right]

theorem pref_cut_left (d : Fin ((l+r)+1) → ℤ) (i : Fin l) :
    entrySign (k:=k) d (Fin.castAdd r i).castSucc =
      entrySign (d ∘ beforeL l r) i.castSucc := by
  have e : finCongr (castLeft l r) (Fin.castAdd r i.castSucc) = (Fin.castAdd r i).castSucc := rfl
  rw [← e,← entrySign_cast,prefix_left]
  rfl

theorem pref_cut_right (d : Fin ((l+r)+1) → ℤ) (i : Fin r) :
    entrySign (k:=k) d (Fin.natAdd l i).castSucc =
      Weight.χ k (∑ j, d (beforeR l r j)) * entrySign (d ∘ afterR l r) i.castSucc := by
  have e : finCongr (castRight l r) (Fin.natAdd l i.castSucc) = (Fin.natAdd l i).castSucc := rfl
  rw [← e,← entrySign_cast,prefix_right]
  rfl

def inputLeft (l r : ℕ) : T ((l+r)+1) →ₗ[k] T (l+1) ⊗[k] T r :=
  (split 1 (l+1) r).toLinearMap.comp (castT (castLeft l r).symm).toLinearMap

def inputRight (l r : ℕ) : T ((l+r)+1) →ₗ[k] T l ⊗[k] T (r+1) :=
  (split 1 l (r+1)).toLinearMap.comp (castT (castRight l r).symm).toLinearMap

omit [Fintype I] in
theorem split_packed (z : Fin (l+r) → P) :
    split 1 l r (packedTensor z) = packedTensor (left z) ⊗ₜ[k] packedTensor (right z) := split_at _ _ _ _

omit [Fintype I] in
theorem inputLeft_at (z : Fin ((l+r)+1) → P) :
    inputLeft l r (packedTensor z) =
      packedTensor (z ∘ beforeL l r) ⊗ₜ[k] packedTensor (z ∘ afterL l r) := by
  rw [inputLeft,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,castT_at,split_packed]
  rfl

omit [Fintype I] in
theorem inputRight_at (z : Fin ((l+r)+1) → P) :
    inputRight l r (packedTensor z) =
     packedTensor (z ∘ beforeR l r) ⊗ₜ[k] packedTensor (z ∘ afterR l r) := by
  rw [inputRight,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,castT_at,split_packed]
  rfl

theorem source_binary_point (o : Weight.Labels I) (z : Fin ((l+r)+1) → P) :
    split 1 l r (orderedBinary o (l+r) (packedTensor z)) =
      TensorProduct.map (orderedBinary o l) (LinearMap.id : T r →ₗ[k] T r)
        (inputLeft l r (packedTensor z)) +
      TensorProduct.map (parityOrdered l) (orderedBinary o r)
        (inputRight l r (packedTensor z)) := by
  rw [ordered_at,map_smul,map_sum,Fin.sum_univ_add,smul_add,inputLeft_at,inputRight_at,
    TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,ordered_at,ordered_at,
    parityOrdered_at,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    TensorProduct.sum_tmul,TensorProduct.tmul_sum]
  simp only [Finset.smul_sum]
  apply congrArg₂ (fun a b : T l ⊗[k] T r => a+b)
  · apply sum_congr rfl
    intro i _
    apply congrArg ((2:k)⁻¹ • ·)
    rw [map_smul,pref_cut_left,split_packed,source_left_left,source_right_left,TensorProduct.smul_tmul']
    rfl
  · apply sum_congr rfl
    intro i _
    apply congrArg ((2:k)⁻¹ • ·)
    rw [map_smul,pref_cut_right,split_packed,source_left_right,source_right_right,TensorProduct.smul_tmul_smul]
    rfl

theorem source_binary_deconcat (o : Weight.Labels I) (l r : ℕ) :
    (split 1 l r).toLinearMap.comp (orderedBinary o (l+r)) =
      (TensorProduct.map (orderedBinary o l) (LinearMap.id : T r →ₗ[k] T r)).comp (inputLeft l r) +
      (TensorProduct.map (parityOrdered l) (orderedBinary o r)).comp (inputRight l r) := by
  refine TargetAction.tensor_ext (k:=k) B (m:=(l+r)+1) (Z:=T l ⊗[k] T r) ?_
  intro d x
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe]
  exact source_binary_point o (fun i => ⟨d i,x i⟩)

#print axioms source_binary_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
