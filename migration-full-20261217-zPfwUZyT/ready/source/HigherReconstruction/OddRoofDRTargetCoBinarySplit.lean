import HigherReconstruction.OddRoofDRTargetCoBinaryWord

/-! Graded co-Leibniz for the literal adjacent binary map on the actual
mixed ordered normalized target tensors. The pair is wholly on one
side of each output seam, with the right-pair prefix sign. -/
noncomputable section
namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary
open Finset DiscChart
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial (Palette)
open Grid.Sym.Power.Slice (left right)
open scoped TensorProduct DirectSum Classical
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 120000

variable {k I : Type} [Field k] [Fintype I] [DecidableEq I]
  (P : Palette k I) (W : ℕ)
local notation "A₀" => Out P W
local notation "O₀" => TargetAction.OutTensor (k:=k) P W
local notation "G₀" => TargetAction.Degree P W
variable {l r : ℕ}

theorem eL (l r : ℕ) : (l+1)+r=(l+r)+1 := by omega
theorem eR (l r : ℕ) : l+(r+1)=(l+r)+1 := by omega

def L₁ (l r : ℕ) (i : Fin (l+1)) : Fin ((l+r)+1) :=
  finCongr (eL l r) (Fin.castAdd r i)
def R₀ (l r : ℕ) (i : Fin r) : Fin ((l+r)+1) :=
  finCongr (eL l r) (Fin.natAdd (l+1) i)
def L₀ (l r : ℕ) (i : Fin l) : Fin ((l+r)+1) :=
  finCongr (eR l r) (Fin.castAdd (r+1) i)
def R₁ (l r : ℕ) (i : Fin (r+1)) : Fin ((l+r)+1) :=
  finCongr (eR l r) (Fin.natAdd l i)

theorem left_site_left (z : Fin ((l+r)+1) → A₀) (i : Fin l) :
    left (siteWord P W z (Fin.castAdd r i)) = siteWord P W (z ∘ L₁ l r) i := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [left,siteWord]
    rfl
  · have e : Fin.castAdd r j ≠ Fin.castAdd r i := by
      intro e
      exact h (Fin.ext (congrArg (fun t : Fin (l+r) => t.val) e))
    simp only [left,siteWord,if_neg h,if_neg e,Function.comp_apply]
    by_cases q : j ≤ i
    · rw [eraseRight_left q,eraseRight_left (show Fin.castAdd r j ≤ Fin.castAdd r i from q)]
      rfl
    · have q' : i < j := lt_of_not_ge q
      rw [eraseRight_right q',eraseRight_right (show Fin.castAdd r i < Fin.castAdd r j from q')]
      rfl

theorem right_site_left (z : Fin ((l+r)+1) → A₀) (i : Fin l) :
    right (siteWord P W z (Fin.castAdd r i)) = z ∘ R₀ l r := by
  funext j
  have h := TargetCoUnary.cast_lt_nat i j
  simp only [right,siteWord,if_neg h.ne.symm,eraseRight_right h,Function.comp_apply]
  apply congrArg z
  apply Fin.ext
  change l+j.val+1=l+1+j.val
  omega

theorem left_site_right (z : Fin ((l+r)+1) → A₀) (i : Fin r) :
    left (siteWord P W z (Fin.natAdd l i)) = z ∘ L₀ l r := by
  funext j
  have h := TargetCoUnary.cast_lt_nat j i
  simp only [left,siteWord,if_neg h.ne,eraseRight_left h.le,Function.comp_apply]
  rfl

theorem right_site_right (z : Fin ((l+r)+1) → A₀) (i : Fin r) :
    right (siteWord P W z (Fin.natAdd l i)) = siteWord P W (z ∘ R₁ l r) i := by
  funext j
  by_cases h : j=i
  · subst j
    simp only [right,siteWord,Function.comp_apply]
    apply congrArg₂ (bracketLetter P W)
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
    simp only [right,siteWord,if_neg h,if_neg e,Function.comp_apply]
    by_cases q : j ≤ i
    · have q₀ : Fin.natAdd l j ≤ Fin.natAdd l i := by
        change l+j.val ≤ l+i.val
        have e : j.val ≤ i.val := q
        omega
      rw [eraseRight_left q,eraseRight_left q₀]
      rfl
    · have q' : i < j := lt_of_not_ge q
      have q₀ : Fin.natAdd l i < Fin.natAdd l j := by
        change l+i.val < l+j.val
        have e : i.val < j.val := q'
        omega
      rw [eraseRight_right q',eraseRight_right q₀]
      apply congrArg z
      apply Fin.ext
      change l+j.val+1=l+(j.val+1)
      omega

theorem cast_sign {m n : ℕ} (e : m=n) (d : Fin n → ℤ) (i : Fin m) :
    TargetUnary.sign k (d ∘ finCongr e) i = TargetUnary.sign k d (finCongr e i) := by
  subst n
  rfl

theorem left_site_sign (d : Fin ((l+r)+1) → ℤ) (i : Fin l) :
    TargetUnary.sign k d (Fin.castAdd r i).castSucc =
      TargetUnary.sign k (d ∘ L₁ l r) i.castSucc := by
  have e : finCongr (eL l r) (Fin.castAdd r i.castSucc) = (Fin.castAdd r i).castSucc := rfl
  rw [← e,← cast_sign,TargetCoUnary.sign_left]
  rfl

theorem right_site_sign (d : Fin ((l+r)+1) → ℤ) (i : Fin r) :
    TargetUnary.sign k d (Fin.natAdd l i).castSucc =
      Weight.χ k (∑ j, d (L₀ l r j)) * TargetUnary.sign k (d ∘ R₁ l r) i.castSucc := by
  have e : finCongr (eR l r) (Fin.natAdd l i.castSucc) = (Fin.natAdd l i).castSucc := rfl
  rw [← e,← cast_sign,TargetCoUnary.sign_right]
  rfl

def splitLeft (l r : ℕ) : O₀ ((l+r)+1) →ₗ[k] O₀ (l+1) ⊗[k] O₀ r :=
  (OrderedSplit.out P W (l+1) r).toLinearMap.comp (castOut P W (eL l r).symm).toLinearMap

def splitRight (l r : ℕ) : O₀ ((l+r)+1) →ₗ[k] O₀ l ⊗[k] O₀ (r+1) :=
  (OrderedSplit.out P W l (r+1)).toLinearMap.comp (castOut P W (eR l r).symm).toLinearMap

theorem splitLeft_at (d : Fin ((l+r)+1) → ℤ) (x : ∀ i, G₀ (d i)) :
    splitLeft P W l r (TargetAction.pure G₀ d x) =
      TargetAction.pure G₀ (d ∘ L₁ l r) (fun i => x (L₁ l r i)) ⊗ₜ[k]
        TargetAction.pure G₀ (d ∘ R₀ l r) (fun i => x (R₀ l r i)) := by
  rw [splitLeft,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,castOut_pure,
    OrderedSplit.out_homogeneous]
  rfl

theorem splitRight_at (d : Fin ((l+r)+1) → ℤ) (x : ∀ i, G₀ (d i)) :
    splitRight P W l r (TargetAction.pure G₀ d x) =
      TargetAction.pure G₀ (d ∘ L₀ l r) (fun i => x (L₀ l r i)) ⊗ₜ[k]
        TargetAction.pure G₀ (d ∘ R₁ l r) (fun i => x (R₁ l r i)) := by
  rw [splitRight,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.coe_coe,castOut_pure,
    OrderedSplit.out_homogeneous]
  rfl

theorem binary_point (d : Fin ((l+r)+1) → ℤ) (x : ∀ i, G₀ (d i)) :
    OrderedSplit.out P W l r (binary P W (l+r) (TargetAction.pure G₀ d x)) =
      TensorProduct.map (binary P W l) LinearMap.id (splitLeft P W l r (TargetAction.pure G₀ d x)) +
      TensorProduct.map (TargetCoUnary.parity G₀ l) (binary P W r)
        (splitRight P W l r (TargetAction.pure G₀ d x)) := by
  rw [binary_at,map_smul,map_sum,Fin.sum_univ_add,smul_add,splitLeft_at,splitRight_at,
    TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,binary_at,binary_at,
    TargetCoUnary.parity_at,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
    TensorProduct.sum_tmul,TensorProduct.tmul_sum]
  simp only [Finset.smul_sum]
  apply congrArg₂ (fun a b : O₀ l ⊗[k] O₀ r => a+b)
  · apply sum_congr rfl
    intro i _
    apply congrArg ((2:k)⁻¹ • ·)
    rw [map_smul,left_site_sign]
    change _ • OrbitSplit.split G₀ l r (PiTensorProduct.tprod k (siteWord P W _ _)) = _
    rw [TargetCoUnary.word_split,left_site_left,right_site_left,TensorProduct.smul_tmul']
    rfl
  · apply sum_congr rfl
    intro i _
    apply congrArg ((2:k)⁻¹ • ·)
    rw [map_smul,right_site_sign]
    have e := TargetCoUnary.word_split (k:=k) G₀ (l:=l) (r:=r)
      (siteWord P W (toLetter P W d x) (Fin.natAdd l i))
    change OrderedSplit.out P W l r (PiTensorProduct.tprod k
      (siteWord P W (toLetter P W d x) (Fin.natAdd l i))) = _ at e
    rw [left_site_right,right_site_right] at e
    rw [e,TensorProduct.smul_tmul_smul]
    rfl

theorem binary_deconcat (l r : ℕ) :
    (OrderedSplit.out P W l r).toLinearMap.comp (binary P W (l+r)) =
      (TensorProduct.map (binary P W l) (LinearMap.id : O₀ r →ₗ[k] O₀ r)).comp (splitLeft P W l r) +
      (TensorProduct.map (TargetCoUnary.parity G₀ l) (binary P W r)).comp (splitRight P W l r) := by
  refine TargetAction.tensor_ext G₀ (m:=(l+r)+1) (Z:=O₀ l ⊗[k] O₀ r) ?_
  intro d x
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearEquiv.coe_coe]
  exact binary_point P W d x

#print axioms left_site_left
#print axioms right_site_right
#print axioms left_site_sign
#print axioms right_site_sign
#print axioms binary_deconcat
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.PolyComparison.Flow.Stage.Shift.Homogeneous.Collector.TargetCoBinary

