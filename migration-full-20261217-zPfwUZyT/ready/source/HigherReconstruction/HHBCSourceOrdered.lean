import HigherReconstruction.HHBCSourcePacked
import HigherReconstruction.OddRoofSpinOrder
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
open Collector TargetAction
open DiscChart Grid.Sym Grid.Sym.Power.Slice
open scoped TensorProduct Classical
open Finset
variable {k I : Type} [Field k] [Fintype I] [DecidableEq I] {W m n : ℕ}
set_option maxHeartbeats 1500000
local notation "B" => Mixed.Grade k I W 1
local notation "T" => S k I W 1
local notation "P" => Sigma B
local notation "G" => V (k:=k) (I:=I) (W:=W) 1

def castT {m n : ℕ} (e : m=n) : T m ≃ₗ[k] T n :=
  PiTensorProduct.reindex k (fun _ : Fin m => G) (finCongr e)

omit [Fintype I] in
theorem castT_at {m n : ℕ} (e : m=n) (x : Fin m → P) :
    castT e (packedTensor x) = packedTensor (x ∘ (finCongr e).symm) :=
  PiTensorProduct.reindex_tprod (finCongr e)
    (fun i => letter (k:=k) B (x i).1 (x i).2)

def entrySign (d : Fin m → ℤ) (i : Fin m) : k :=
  Weight.χ k (∑ j ∈ (Finset.univ.filter (· < i)), d j)

def sourceWord (o : Weight.Labels I) (x : Fin (m+1) → P) (i j : Fin m) : P :=
  if j=i then binaryHead o (x i.castSucc) (x i.succ) else x (i.succ.succAbove j)

private theorem widthOut (i : Fin m) : 1+(m-1)=m := by have := i.isLt; omega
private theorem widthIn (i : Fin m) : 2+(m-1)=m+1 := by have := i.isLt; omega

def orderedSite (o : Weight.Labels I) (i : Fin m) : T (m+1) →ₗ[k] T m :=
  let inE := castT (k:=k) (I:=I) (W:=W) (widthIn i).symm
  let outE := castT (k:=k) (I:=I) (W:=W) (widthOut i)
  outE.toLinearMap.comp ((adjacentSlot o ((finCongr (widthOut i)).symm i)).comp inE.toLinearMap)

def orderedBinary (o : Weight.Labels I) (m : ℕ) : T (m+1) →ₗ[k] T m :=
  (2:k)⁻¹ • ∑ i : Fin m, orderedSite o i

theorem ordered_zero (o : Weight.Labels I) : orderedBinary (k:=k) (W:=W) o 0 = 0 := by
  simp [orderedBinary]

omit [Fintype I] in
theorem prefix_positions {d : Fin (2+n) → ℤ} (j : Fin (1+n)) :
    Weight.χ k (∑ i : Fin n, if i.val < j.val then eraseAt 2 j d i else 0) =
      entrySign (k:=k) d ⟨j.val,by omega⟩ := by
  let e := finCongr (Nat.add_comm n 2)
  rw [entrySign,Finset.sum_filter,
    ← Equiv.sum_comp e (fun i : Fin (2+n) => if i < ⟨j.val,by omega⟩ then d i else 0),
    Fin.sum_univ_add]
  have hz (i : Fin 2) : ¬ e (Fin.natAdd n i) < ⟨j.val,by omega⟩ := by
    change ¬ n+i.val < j.val
    omega
  simp only [hz,if_false,sum_const_zero,add_zero]
  apply congrArg
  apply Finset.sum_congr rfl
  intro i _
  change (if i.val < j.val then eraseAt 2 j d i else 0) =
    (if i.val < j.val then d (e (Fin.castAdd 2 i)) else 0)
  by_cases h : i.val < j.val
  · rw [if_pos h,if_pos h,eraseAt_val]
    apply congrArg d
    apply Fin.ext
    simp [h,e]
  · rw [if_neg h,if_neg h]

theorem entrySign_cast {a b : ℕ} (e : a=b) (d : Fin b → ℤ) (i : Fin a) :
    entrySign (k:=k) (d ∘ finCongr e) i = entrySign (k:=k) d (finCongr e i) := by
  subst b
  rfl

theorem orderedSite_at (o : Weight.Labels I) (x : Fin (m+1) → P) (i : Fin m) :
    orderedSite o i (packedTensor x) =
      entrySign (k:=k) (fun j => (x j).1) i.castSucc • packedTensor (sourceWord o x i) := by
  let j := (finCongr (widthOut i)).symm i
  let y := x ∘ (finCongr (widthIn i))
  change castT (widthOut i) (adjacentSlot o j (castT (widthIn i).symm (packedTensor x))) = _
  have h : castT (widthIn i).symm (packedTensor x) = packedTensor y := castT_at _ _
  rw [h,adjacent_packed,map_smul,castT_at]
  have ep : (⟨j.val,by omega⟩ : Fin (2+(m-1))) =
      (finCongr (widthIn i)).symm i.castSucc := Fin.ext rfl
  have hs : entrySign (k:=k) (fun a => (y a).1) ⟨j.val,by omega⟩ =
      entrySign (k:=k) (fun a => (x a).1) i.castSucc := by
    rw [ep]
    change entrySign (k:=k) ((fun a => (x a).1) ∘ finCongr (widthIn i))
      ((finCongr (widthIn i)).symm i.castSucc) = _
    rw [entrySign_cast,Equiv.apply_symm_apply]
  change Weight.χ k (∑ q : Fin (m-1), if q.val < j.val then eraseAt 2 j (fun a => (y a).1) q else 0) • _ = _
  rw [prefix_positions,hs]
  congr 1
  apply congrArg packedTensor
  funext l
  let l' := (finCongr (widthOut i)).symm l
  change replaceAt 2 j y (binaryHead o (blockAt 2 j y 0) (blockAt 2 j y 1)) l' =
    sourceWord o x i l
  by_cases h : l < i
  · have h' : l' < j := h
    rw [replaceAt_before _ _ _ _ h',sourceWord,if_neg h.ne]
    have e : i.succ.succAbove l = l.castSucc := by
      apply Fin.succAbove_of_castSucc_lt
      change l.val < i.val+1
      have hh : l.val < i.val := h
      omega
    rw [e]
    rfl
  · by_cases he : l=i
    · subst l
      rw [replaceAt_here,sourceWord,if_pos rfl,(neighboring j y).1,(neighboring j y).2]
      rfl
    · have h' : i < l := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm he)
      have h'' : j < l' := h'
      rw [replaceAt_after _ _ _ _ h'',sourceWord,if_neg he]
      have e : i.succ.succAbove l = l.succ := by
        apply Fin.succAbove_of_le_castSucc
        change i.val+1 ≤ l.val
        have hh : i.val < l.val := h'
        omega
      rw [e]
      rfl

theorem ordered_at (o : Weight.Labels I) (x : Fin (m+1) → P) :
    orderedBinary o m (packedTensor x) =
     (2:k)⁻¹ • ∑ i : Fin m, entrySign (k:=k) (fun j => (x j).1) i.castSucc •
       packedTensor (sourceWord o x i) := by
  simp only [orderedBinary,LinearMap.smul_apply,LinearMap.sum_apply,orderedSite_at]

#print axioms castT_at
#print axioms orderedSite_at
#print axioms ordered_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.SourcePair
end
