import HigherReconstruction.OddRoofDRCollectBlocks

/-! The actual permutation of dependent slots induced by a permutation of
the ordered Taylor blocks, and its graded Koszul exponent. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.BlockSign
open Finset
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Grid.Sym
open scoped Classical
variable {n m : ℕ}

def reorder (c : Cut n m) (ρ : Equiv.Perm (Fin m)) : Cut n m :=
  ⟨c.val ∘ ρ,fun j => c.property.1 (ρ j), (Equiv.sum_comp ρ (sizes c)).trans c.property.2⟩

def cellPermutation (c : Cut n m) (ρ : Equiv.Perm (Fin m)) :
    Bang.Cell (sizes (reorder c ρ)) ≃ Bang.Cell (sizes c) :=
  Equiv.sigmaCongrLeft (β:=fun j => Fin (sizes c j)) ρ

def slotPermutation (c : Cut n m) (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  ((unfoldCut (reorder c ρ)).symm.trans (cellPermutation c ρ)).trans (unfoldCut c)

theorem slot_at (c : Cut n m) (ρ : Equiv.Perm (Fin m))
    (a : Fin m) (u : Fin (sizes c (ρ a))) :
    slotPermutation c ρ (unfoldCut (reorder c ρ) ⟨a,u⟩) =
      unfoldCut c ⟨ρ a,u⟩ := by
  simp [slotPermutation,cellPermutation]
  rfl

private def before (c : Cut n m) (a : Fin m) : ℕ :=
  ∑ i ∈ univ with i < a, sizes c i

private theorem unfold_val (c : Cut n m) (a : Fin m) (u : Fin (sizes c a)) :
    (unfoldCut c ⟨a,u⟩).val = before c a + u.val := by
  simp only [unfoldCut,Equiv.trans_apply,finCongr_apply,Fin.coe_cast,finSigmaFinEquiv_apply]
  unfold before
  congr 1
  let e : Fin a.val ≃ {i : Fin m // i < a} :=
    ⟨fun i => ⟨Fin.castLE a.is_lt.le i,i.is_lt⟩,
      fun i => ⟨i.val.val,i.property⟩,fun _ => rfl,fun _ => rfl⟩
  calc
    (∑ i : Fin a.val, sizes c (Fin.castLE a.is_lt.le i)) =
        ∑ i : {i : Fin m // i < a}, sizes c i.val :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ i ∈ univ with i < a, sizes c i :=
      (Finset.sum_subtype (univ.filter (· < a)) (by simp) (sizes c)).symm

theorem block_before (c : Cut n m) {a b : Fin m} (h : a < b)
    (u : Fin (sizes c a)) (v : Fin (sizes c b)) :
    unfoldCut c ⟨a,u⟩ < unfoldCut c ⟨b,v⟩ := by
  change (unfoldCut c ⟨a,u⟩).val < (unfoldCut c ⟨b,v⟩).val
  rw [unfold_val,unfold_val]
  have hsub : insert a (univ.filter (fun i : Fin m => i < a)) ⊆ univ.filter (· < b) := by
    intro i hi
    simp only [mem_insert,mem_filter,mem_univ,true_and] at hi ⊢
    exact hi.elim (fun e => e.symm ▸ h) (fun g => g.trans h)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f:=sizes c) hsub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simp)] at hsum
  change sizes c a + before c a ≤ before c b at hsum
  have hu := u.is_lt
  omega

theorem same_block (c : Cut n m) (a : Fin m) (u v : Fin (sizes c a)) :
    unfoldCut c ⟨a,u⟩ < unfoldCut c ⟨a,v⟩ ↔ u < v := by
  change (unfoldCut c ⟨a,u⟩).val < (unfoldCut c ⟨a,v⟩).val ↔ u.val < v.val
  rw [unfold_val,unfold_val]
  omega

theorem distinct_blocks (c : Cut n m) {a b : Fin m} (h : a ≠ b)
    (u : Fin (sizes c a)) (v : Fin (sizes c b)) :
    unfoldCut c ⟨a,u⟩ < unfoldCut c ⟨b,v⟩ ↔ a < b := by
  rcases Fin.lt_or_lt_of_ne h with h | h
  · exact ⟨fun _ => h,fun _ => block_before c h u v⟩
  · exact ⟨fun h' => (not_lt_of_gt (block_before c h v u) h').elim,
      fun h' => (not_lt_of_gt h h').elim⟩

theorem tick_block (c : Cut n m) (ρ : Equiv.Perm (Fin m)) (d : Fin n → ℤ)
    (a b : Fin m) (u : Fin (sizes c (ρ a))) (v : Fin (sizes c (ρ b))) :
    tick d (slotPermutation c ρ) (unfoldCut (reorder c ρ) ⟨a,u⟩)
        (unfoldCut (reorder c ρ) ⟨b,v⟩) =
      if a < b ∧ ρ b < ρ a then d (unfoldCut c ⟨ρ a,u⟩) * d (unfoldCut c ⟨ρ b,v⟩) else 0 := by
  unfold tick
  rw [slot_at,slot_at]
  by_cases h : a = b
  · subst b
    simp only [same_block,lt_self_iff_false,false_and,if_false]
    exact if_neg (fun h => not_lt_of_gt h.1 h.2)
  · have h' : ρ b ≠ ρ a := fun e => h (ρ.injective e.symm)
    have h₁ := distinct_blocks (reorder c ρ) h u v
    have h₂ := distinct_blocks c h' v u
    simp only [h₁,h₂]

def blockDegree (c : Cut n m) (d : Fin n → ℤ) (a : Fin m) : ℤ :=
  ∑ u : Fin (sizes c a), d (unfoldCut c ⟨a,u⟩)

theorem inversion_exponent (c : Cut n m) (ρ : Equiv.Perm (Fin m)) (d : Fin n → ℤ) :
    inversions d (slotPermutation c ρ) = inversions (blockDegree c d) ρ := by
  unfold inversions
  let b := unfoldCut (reorder c ρ)
  rw [← Equiv.sum_comp b]
  simp_rw [← Equiv.sum_comp b (fun j => tick d (slotPermutation c ρ) (b _) j)]
  simp_rw [Fintype.sum_sigma]
  simp only [b,tick_block]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : a < j ∧ ρ j < ρ a
  · simp only [tick,if_pos h,blockDegree]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    rfl
  · simp [tick,h]

def cutPermutation (ρ : Equiv.Perm (Fin m)) : Equiv.Perm (Cut n m) where
  toFun c := reorder c ρ
  invFun c := reorder c ρ.symm
  left_inv c := by
    apply Subtype.ext
    funext j
    change c.val (ρ (ρ.symm j)) = c.val j
    rw [ρ.apply_symm_apply]
  right_inv c := by
    apply Subtype.ext
    funext j
    change c.val (ρ.symm (ρ j)) = c.val j
    rw [ρ.symm_apply_apply]

theorem readIndex_reorder (c : Cut n m) (ρ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) (a : Fin m) (u : Fin (sizes c (ρ a))) :
    readIndex (reorder c ρ) (π * slotPermutation c ρ) ⟨a,u⟩ =
      readIndex c π ⟨ρ a,u⟩ := by
  change π (slotPermutation c ρ (unfoldCut (reorder c ρ) ⟨a,u⟩)) =
    π (unfoldCut c ⟨ρ a,u⟩)
  rw [slot_at]

theorem internal_reorder (k : Type) [Field k] (c : Cut n m)
    (ρ : Equiv.Perm (Fin m)) : internal k (reorder c ρ) = internal k c := by
  change (∏ j : Fin m, (((sizes c (ρ j)).factorial : k)))⁻¹ =
    (∏ j : Fin m, (((sizes c j).factorial : k)))⁻¹
  exact congrArg Inv.inv (Equiv.prod_comp ρ (fun j => ((sizes c j).factorial : k)))

theorem term_weight_reorder (k : Type) [Field k] (c : Cut n m)
    (ρ : Equiv.Perm (Fin m)) (π : Equiv.Perm (Fin n)) (d : Fin n → ℤ) :
    Weight.χ k (inversions d (π * slotPermutation c ρ)) * internal k (reorder c ρ) =
      (Weight.χ k (inversions d π) * internal k c) *
        Weight.χ k (inversions (blockDegree c (d ∘ π)) ρ) := by
  rw [sign_cocycle, inversion_exponent, internal_reorder]
  ring

section ReadTensor
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open scoped DirectSum TensorProduct
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  {P : Palette k I} {W : ℕ}
  (T : Series P W) (degree rate : Fin n → ℤ) (hr : ∀ i, 1 ≤ rate i)

include hr in
private theorem positive_row {s : ℕ} (idx : Fin s → Fin n) (hs : 0 < s) :
    1 ≤ ∑ i, rate (idx i) := by
  have h : (∑ _ : Fin s, (1:ℤ)) ≤ ∑ i, rate (idx i) :=
    sum_le_sum fun i _ => hr (idx i)
  have h' : (1:ℤ) ≤ s := by exact_mod_cast hs
  exact h'.trans (by simpa using h)

private def blockValue {s : ℕ} (idx : Fin s → Fin n) (hs : 0 < s)
    (x : ∀ i, Piece k I W degree rate i) : Out P W :=
  DirectSum.lof k ℤ (fun p => ↥(tail P .even (W:ℤ) 1 (p+1)))
    (∑ i, degree (idx i))
    (Submodule.inclusion (tail_mono P (positive_row rate hr idx hs))
      (bounded T (degree ∘ idx) (rate ∘ idx) (fun i => hr (idx i)) (fun i => x (idx i))))


theorem term_at_blockValues (c : Cut n m) (π : Equiv.Perm (Fin n))
    (x : ∀ i, Piece k I W degree rate i) :
    term T degree rate hr c π (PiTensorProduct.tprod k x) =
      PiTensorProduct.tprod k
        (fun j => blockValue T degree rate hr (fun t => readIndex c π ⟨j,t⟩) (sizes_pos c j) x) := by
  rw [term_at]
  rfl

theorem term_tensor_reorder (c : Cut n m) (ρ : Equiv.Perm (Fin m))
    (π : Equiv.Perm (Fin n)) :
    term T degree rate hr (reorder c ρ) (π * slotPermutation c ρ) =
      (PiTensorProduct.reindex k (fun _ : Fin m => Out P W) ρ.symm).toLinearMap.comp
        (term T degree rate hr c π) := by
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [term_at_blockValues,term_at_blockValues,PiTensorProduct.reindex_tprod]
  congr 1
  funext j
  rw [Equiv.symm_symm]
  have h : (fun t : Fin (sizes c (ρ j)) => readIndex (reorder c ρ)
          (π * slotPermutation c ρ) ⟨j,t⟩) =
      fun t => readIndex c π ⟨ρ j,t⟩ := by
    funext t
    exact readIndex_reorder c ρ π j t
  exact congrArg (fun idx => blockValue T degree rate hr idx (sizes_pos c (ρ j)) x) h

end ReadTensor

#print axioms block_before
#print axioms tick_block
#print axioms inversion_exponent
#print axioms readIndex_reorder
#print axioms term_weight_reorder
#print axioms term_tensor_reorder
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.BlockSign
