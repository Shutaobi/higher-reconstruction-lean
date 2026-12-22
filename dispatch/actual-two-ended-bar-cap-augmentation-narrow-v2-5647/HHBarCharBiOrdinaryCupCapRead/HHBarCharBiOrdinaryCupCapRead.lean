import HigherReconstruction.HHBarCharBiOrdinaryCupSigns
import HigherReconstruction.HHBarCharBiRead

/-! Literal word-level ordinary cup and the correctly graded suffix cap
on the same two-sided bar. The cap's augmentation is the exact existing
coevaluation, before any assertion of chain-map or composition. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar

open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct

variable {k A : Type*} [Field k] {g : A → ℤ} (D : RawDG k g)

theorem algebraicCup_word (m : ℤ) (f h : Co k A) (w : List A) :
    algebraicCup D m f h (word w) =
      ((splits w).map fun (l,r) => koszulSign k (m*degree g l) •
        D.mul (f (word l)) (h (word r))).sum := by
  rw [algebraicCup,conv,LinearMap.comp_apply,LinearMap.comp_apply,deconcat_word,
    map_list_sum,map_list_sum]
  simp only [List.map_map]
  apply congrArg List.sum
  apply congrArg (fun q : List A × List A → L k A => (splits w).map q)
  funext x
  rcases x with ⟨l,r⟩
  change (TensorProduct.lift D.mul)
      (TensorProduct.map (f.comp (signOp g m)) h (word l ⊗ₜ[k] word r)) =
    koszulSign k (m*degree g l) • D.mul (f (word l)) (h (word r))
  simp only [TensorProduct.map_tmul,TensorProduct.lift.tmul,LinearMap.comp_apply,
    signOp_word,map_smul,LinearMap.smul_apply]

def algebraicCapTerm (m : ℤ) (f : Co k A) (a b : L k A) (l r : List A) : V k A :=
  koszulSign k (m*degree g l) •
    (letter (θ g m a) * word l * letter (D.mul (θ g 1 (f (word r))) b))

def algebraicCapCell (m : ℤ) (f : Co k A) (a b : L k A) : Op k A :=
  onWord (fun w => ((splits w).map fun (l,r) => algebraicCapTerm D m f a b l r).sum)

theorem algebraicCapCell_word (m : ℤ) (f : Co k A) (a b : L k A) (w : List A) :
    algebraicCapCell D m f a b (word w) =
      ((splits w).map fun (l,r) => algebraicCapTerm D m f a b l r).sum :=
  on_word _ _

theorem algebraicCapTerm_aug (m : ℤ) (f : Co k A) (a b : L k A) (l r : List A) :
    aug D (algebraicCapTerm D m f a b l r) =
      (koszulSign k (m*degree g l) * counit k A (word l)) •
        D.mul (θ g m a) (D.mul (f (word r)) (θ g 1 b)) := by
  rw [algebraicCapTerm,map_smul,aug_cell,theta_mul,theta_twice,smul_smul]

theorem algebraicCapCell_aug_word (m : ℤ) (f : Co k A) (a b : L k A) (w : List A) :
    aug D (algebraicCapCell D m f a b (word w)) =
      evaluate D m f (letter a * word w * letter b) := by
  rw [algebraicCapCell_word,map_list_sum,List.map_map,eval_cell]
  let term : List A × List A → L k A :=
    fun x => aug D (algebraicCapTerm D m f a b x.1 x.2)
  change ((splits w).map term).sum = D.mul (θ g m a) (D.mul (f (word w)) (θ g 1 b))
  have h₀ : term ([],w) = D.mul (θ g m a) (D.mul (f (word w)) (θ g 1 b)) := by
    change aug D (algebraicCapTerm D m f a b [] w) = _
    simp [algebraicCapTerm_aug,counit_word,degree,sign_zero]
  have ht (c : A) (x : List A × List A) : term (c::x.1,x.2) = 0 := by
    change aug D (algebraicCapTerm D m f a b (c::x.1) x.2) = _
    simp [algebraicCapTerm_aug,counit_word]
  have htail (c : A) (l : List (List A × List A)) :
      (l.map (fun x => term (c::x.1,x.2))).sum = 0 := by
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.map_cons,List.sum_cons]
      change term (c::x.1,x.2) + _ = 0
      rw [ht c x,ih,add_zero]
  cases w with
  | nil => simpa only [splits,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using h₀
  | cons c w =>
    simp only [splits,List.map_cons,List.sum_cons,List.map_map]
    change term ([],c::w) + ((splits w).map (fun x => term (c::x.1,x.2))).sum = _
    rw [htail,add_zero]
    exact h₀

#print axioms algebraicCup_word
#print axioms algebraicCapCell_word
#print axioms algebraicCapTerm_aug
#print axioms algebraicCapCell_aug_word
end HigherReconstruction.Characteristic.DiagonalBar
