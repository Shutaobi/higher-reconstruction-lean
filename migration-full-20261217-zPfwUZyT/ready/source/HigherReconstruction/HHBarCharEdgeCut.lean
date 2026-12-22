import HigherReconstruction.HHBarCharEdgeAction
import HigherReconstruction.HHBarUnitCut

/-!
Restrict the actual insertion sum to the first suspended letter and
the remaining word.  This supplies the first face including its sign.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


open Normalization (firstSite shiftedSite sites_cons)
variable (D : RawDG k g)

def frontTask (p w : List A) : V k A :=
  ((splits w).map (fun x => letter (D.m (p ++ x.1)) * word x.2)).sum

theorem frontTask_cons (p : List A) (a : A) (w : List A) :
    frontTask D p (a::w) = letter (D.m p) * word (a::w) + frontTask D (p++[a]) w := by
  simp only [frontTask,splits,List.map_cons,List.sum_cons,List.map_map,Function.comp_def,
    List.append_nil,List.append_assoc,List.singleton_append]

theorem frontTask_long (p w : List A) (h : 3 ≤ p.length) : frontTask D p w = 0 := by
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp hx
  dsimp only
  rw [D.higher _ (by simp; omega),map_zero,zero_mul]

theorem frontTask_pair (i j : A) (w : List A) :
    frontTask D [i,j] w = letter (D.m [i,j]) * word w := by
  cases w with
  | nil => simp [frontTask,splits]
  | cons a w => rw [frontTask_cons,frontTask_long _ _ _ (by simp),add_zero]

theorem split_first (i : A) (w : List A) :
    D.b (word (i::w)) = frontTask D [i] w +
      koszulSign k (g i) • (word [i] * D.b (word w)) := by
  have ss (l : List (ThreePieces A)) (f : ThreePieces A → V k A) (c : k) :
      c • (l.map f).sum = (l.map (fun i => c • f i)).sum := by
    induction l with
    | nil => simp
    | cons i l ih => simp only [List.map_cons,List.sum_cons,smul_add,ih]
  change D.b (word (i::w)) = frontTask D [i] w + koszulSign k (g i) •
    (BarMarked.leftMul (word [i]) (D.b (word w)))
  rw [RawDG.b,insertionBar_word,insertionBar_word,
    ((sites_cons i w).map (insertAt g D.m)).sum_eq,
    List.map_append,List.sum_append,map_list_sum,List.map_map,List.map_map,List.map_map,ss]
  congr 1
  · unfold frontTask
    apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,r⟩ _
    simp only [Function.comp_apply,insertAt,firstSite,word_nil,one_mul,
      List.singleton_append,show degree g [] = 0 by rfl,sign_zero,one_smul]
  · apply congrArg List.sum
    apply List.map_congr_left
    rintro ⟨l,m,r⟩ _
    simp only [Function.comp_apply,insertAt,shiftedSite,leftMul_apply,
      show i::l = [i]++l by rfl,word_append,degree_append,koszulSign_add,
      mul_smul_comm,mul_assoc,smul_smul]
    simp [degree]

theorem split_face (i : A) (w : List A) :
    frontTask D [i] w = -(letter (D.d (letter₀ k i)) * word w)
      - left D (θ g 1 (letter₀ k i)) (word w) := by
  cases w with
  | nil => simp [frontTask,splits,RawDG.m,letter₀,word_nil]
  | cons j w =>
    rw [frontTask_cons,show [i]++[j]=[i,j] by rfl,frontTask_pair,
      RawDG.m,RawDG.m,theta_grade 1 (atom_grade g i),one_mul,
      ← neg_sign,neg_smul,left_neg,left_smul,
      show word (k:=k) (j::w) = letter (letter₀ k j)*word w by
        rw [letter₀,letter_single,one_smul,← word_append]; rfl,
      left_apply,map_neg,map_smul,smul_mul_assoc,neg_mul,sub_neg_eq_add]

theorem b_first (a : L k A) (w : V k A) :
    D.b (letter a * w) = -(letter (D.d a)*w) - left D (θ g 1 a) w
      - letter (θ g 1 a) * D.b w := by
  induction a using letter_ind with
  | zero => simp
  | add a b h j =>
    simp only [map_add,add_mul,left_add,h,j]
    abel
  | smul r i h => simp only [map_smul,smul_mul_assoc,left_smul,h,smul_sub,smul_neg]
  | basis i =>
    induction w using word_ind with
    | zero => simp
    | add u v h j =>
      simp only [map_add,mul_add,h,j]
      abel
    | smul r i h => simp only [map_smul,mul_smul_comm,h,smul_sub,smul_neg]
    | basis v =>
      have e : letter (letter₀ k i) = word [i] := by rw [letter₀,letter_single,one_smul]
      rw [e,← word_append,show [i]++v=i::v by rfl,split_first,split_face,
        theta_grade 1 (atom_grade g i),one_mul,← neg_sign,neg_smul,
        map_neg,map_smul,e,neg_mul,smul_mul_assoc,sub_neg_eq_add]

#print axioms b_first
end HigherReconstruction.Characteristic.DiagonalBar
