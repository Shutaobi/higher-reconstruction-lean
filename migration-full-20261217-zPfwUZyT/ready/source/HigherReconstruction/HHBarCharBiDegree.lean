import HigherReconstruction.HHBarCharBiGrade

/-! Both actions preserve the suspended grading, including negative degrees. -/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


variable (D : RawDG k g)

theorem first_grade {a : L k A} (ha : Grade g (p-1) a) {v : V k A} (hv : v ∈ piece k g q)
    (e : p+q=n) : left D a v ∈ piece k g n := by
  apply map_mem_of_single
  intro i hi
  have h : degree g (FreeMonoid.toList i) = q-2 := (Finsupp.mem_supported k _).mp hv.2 hi
  have l : 2 ≤ (FreeMonoid.toList i).length := (Finsupp.mem_supported k _).mp hv.1 hi
  change left D a (word (FreeMonoid.toList i)) ∈ piece k g n
  generalize FreeMonoid.toList i = w at *
  cases w with
  | nil => simp at l
  | cons i w =>
    have z : word (k:=k) (i::w) = letter (letter₀ k i)*word w := by
      rw [letter₀,letter_single,one_smul,← word_append];rfl
    rw [z,left_apply]
    rw [show i::w = [i]++w by rfl,degree_append,
      show degree g [i]=g i by simp [degree]] at h
    refine ⟨atLeast_mono (atLeast_mul (atLeast_letter _) (show word (k:=k) w ∈ AtLeast k A w.length from supported_word le_rfl))
      (by simp at l;omega),?_⟩
    rw [show n-2=(p-1+g i+1)+degree g w by omega]
    exact grade_mul (letter_grade (graded_mul D ha (atom_grade g i))) (word_grade g w)

theorem last_grade {a : L k A} (ha : Grade g (q-1) a) {v : V k A} (hv : v ∈ piece k g p)
    (e : p+q=n) : right D a v ∈ piece k g n := by
  apply map_mem_of_single
  intro i hi
  have h : degree g (FreeMonoid.toList i) = p-2 := (Finsupp.mem_supported k _).mp hv.2 hi
  have l : 2 ≤ (FreeMonoid.toList i).length := (Finsupp.mem_supported k _).mp hv.1 hi
  change right D a (word (FreeMonoid.toList i)) ∈ piece k g n
  generalize FreeMonoid.toList i = w at *
  cases w using List.reverseRecOn with
  | nil => simp at l
  | append_singleton w i =>
    have z : word (k:=k) (w++[i]) = word w * letter (letter₀ k i) := by
      rw [letter₀,letter_single,one_smul,← word_append]
    rw [z,right_apply]
    rw [degree_append,show degree g [i]=g i by simp [degree]] at h
    refine ⟨atLeast_mono (atLeast_mul (show word (k:=k) w ∈ AtLeast k A w.length from supported_word le_rfl) (atLeast_letter _))
      (by simp at l;omega),?_⟩
    rw [show n-2=degree g w+(g i+(q-1)+1) by omega]
    exact grade_mul (word_grade g w) (letter_grade (graded_mul D (atom_grade g i) ha))

theorem unsuspended {a : L k A} (ha : Grade g (p-1) a) :
    θ g 1 a = koszulSign k p • a := by
  rw [theta_grade 1 ha,sub_add_cancel,one_mul]

theorem gamma_piece {v : V k A} (hv : v ∈ piece k g p) :
    parity g v = koszulSign k p • v := by
  rw [parity_grade hv.2]
  have h : koszulSign k (p-2) = koszulSign k p := by
    rw [show p-2 = p+(-2) by omega,koszulSign_add,
      show koszulSign k (-2) = 1 by rw [koszulSign,if_pos (by decide)],mul_one]
  rw [h]

theorem left_rule {a : L k A} (ha : Grade g (p-1) a) {v : V k A} (hv : v ∈ piece k g q) :
    bd D (left D a v) = left D (D.d a) v + koszulSign k p • left D a (bd D v) := by
  rw [bd_left _ _ hv.1,unsuspended ha,left_smul]

theorem right_rule (a : L k A) {v : V k A} (hv : v ∈ piece k g p) :
    bd D (right D (θ g 1 a) v) = right D (θ g 1 a) (bd D v)
      + koszulSign k p • right D (θ g 1 (D.d a)) v := by
  rw [bd_right _ _ hv.1,gamma_piece hv,map_smul,theta_d,sign_one,neg_one_smul,
    right_neg,smul_neg,sub_eq_add_neg]

#print axioms first_grade
#print axioms last_grade
#print axioms right_rule
end HigherReconstruction.Characteristic.DiagonalBar
