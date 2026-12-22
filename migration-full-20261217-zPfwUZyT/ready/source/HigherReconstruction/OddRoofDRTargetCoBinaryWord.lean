import HigherReconstruction.OddRoofDRTargetCoBinarySlots

/-! The coordinate read of the real adjacent binary map. All untouched
coordinates stay in their original order, and the sign is the degree
of the actual prefix before the contracted pair. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (left)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 110000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "A₀" => Out P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
variable {m : ℕ}

def eraseRight (i j : Fin m) : Fin (m+1) := i.succ.succAbove j

theorem eraseRight_left {i j : Fin m} (h : j ≤ i) : eraseRight i j = j.castSucc := by
  rw [eraseRight,Fin.succAbove_of_castSucc_lt]
  change j.val < i.val+1
  have e : j.val ≤ i.val := h
  omega

theorem eraseRight_right {i j : Fin m} (h : i < j) : eraseRight i j = j.succ := by
  rw [eraseRight,Fin.succAbove_of_le_castSucc]
  change i.val+1 ≤ j.val
  have e : i.val < j.val := h
  omega

def siteWord (z : Fin (m+1) → A₀) (i j : Fin m) : A₀ :=
  if j=i then bracketLetter P W (z i.castSucc) (z i.succ) else z (eraseRight i j)

theorem result_site (z : Fin (m+1) → A₀) (i j : Fin m) :
    result P W i.val (remainder i) (z ∘ finCongr (inWidth i))
        ((finCongr (outWidth i)).symm j) =
      siteWord P W z i j := by
  let a := i.val
  let b := remainder i
  have hsum : a+(1+b)=m := outWidth i
  have hj : j.val < a+(1+b) := by rw [hsum]; exact j.isLt
  by_cases h : j < i
  · let t : Fin a := ⟨j.val,h⟩
    have e : (finCongr (outWidth i)).symm j = Fin.castAdd (1+b) t := Fin.ext rfl
    rw [e,result,Fin.append_left,siteWord,if_neg (ne_of_lt h),eraseRight_left h.le]
    rfl
  · by_cases eq : j=i
    · subst j
      have e : (finCongr (outWidth i)).symm i = Fin.natAdd a (Fin.castAdd b (0:Fin 1)) := Fin.ext (by
        change i.val = a+0
        simp [a])
      rw [e,result,Fin.append_right,Fin.append_left,siteWord,if_pos rfl]
      have u : finCongr (inWidth i) (Fin.natAdd a (Fin.castAdd b (0:Fin 2))) = i.castSucc :=
        Fin.ext (by change a+0=i.val; simp [a])
      have v : finCongr (inWidth i) (Fin.natAdd a (Fin.castAdd b (1:Fin 2))) = i.succ :=
        Fin.ext (by change a+1=i.val+1; rfl)
      exact congrArg₂ (bracketLetter P W) (congrArg z u) (congrArg z v)
    · have lt : i < j := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm eq)
      let t : Fin b := ⟨j.val-(a+1),by have e : a < j.val := lt; omega⟩
      have e : (finCongr (outWidth i)).symm j = Fin.natAdd a (Fin.natAdd 1 t) := Fin.ext (by
        change j.val = a+(1+(j.val-(a+1)))
        have e : a < j.val := lt
        omega)
      rw [e,result,Fin.append_right,Fin.append_right,siteWord,if_neg eq,eraseRight_right lt]
      apply congrArg z
      apply Fin.ext
      change a+(2+(j.val-(a+1))) = j.val+1
      have e : a < j.val := lt
      omega

theorem prefix_site (d : Fin (m+1) → ℤ) (i : Fin m) :
    Weight.χ k (∑ j, left (d ∘ finCongr (inWidth i)) j) =
      TargetUnary.sign k d i.castSucc := by
  let a := i.val
  let b := remainder i
  let e := finCongr (inWidth i)
  rw [TargetUnary.sign,Finset.sum_filter,← Equiv.sum_comp e (fun j => if j < i.castSucc then d j else 0),
    Fin.sum_univ_add]
  have hl (j : Fin a) : e (Fin.castAdd (2+b) j) < i.castSucc := by
    change j.val < i.val
    exact j.isLt
  have hr (j : Fin (2+b)) : ¬ e (Fin.natAdd a j) < i.castSucc := by
    change ¬ a+j.val < i.val
    have h : a=i.val := rfl
    omega
  change Weight.χ k (∑ j : Fin a, d (e (Fin.castAdd (2+b) j))) =
    Weight.χ k ((∑ j : Fin a, if e (Fin.castAdd (2+b) j) < i.castSucc then d (e (Fin.castAdd (2+b) j)) else 0) +
      (∑ j : Fin (2+b), if e (Fin.natAdd a j) < i.castSucc then d (e (Fin.natAdd a j)) else 0))
  simp only [hl,hr,if_true,if_false,sum_const_zero,add_zero]

theorem site_at (d : Fin (m+1) → ℤ) (x : ∀ i, G₀ (d i)) (i : Fin m) :
    site P W i (TargetAction.pure G₀ d x) =
      (2:k)⁻¹ • TargetUnary.sign k d i.castSucc • PiTensorProduct.tprod k
        (siteWord P W (toLetter P W d x) i) := by
  simp only [site,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [castOut_pure,adjacent_at,map_smul,map_smul,castOut_word]
  simp only [finCongr_symm]
  rw [prefix_site]
  apply congrArg (fun z => (2:k)⁻¹ • TargetUnary.sign k d i.castSucc • PiTensorProduct.tprod k z)
  funext j
  exact result_site P W (toLetter P W d x) i j

theorem binary_at (d : Fin (m+1) → ℤ) (x : ∀ i, G₀ (d i)) :
    binary P W m (TargetAction.pure G₀ d x) =
      (2:k)⁻¹ • ∑ i : Fin m, TargetUnary.sign k d i.castSucc • PiTensorProduct.tprod k
        (siteWord P W (toLetter P W d x) i) := by
  simp only [binary,LinearMap.sum_apply,site_at,Finset.smul_sum]

#print axioms result_site
#print axioms prefix_site
#print axioms site_at
#print axioms binary_at
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary

