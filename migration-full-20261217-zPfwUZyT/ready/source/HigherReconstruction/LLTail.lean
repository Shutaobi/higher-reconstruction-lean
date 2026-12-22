import HigherReconstruction.LLTyped
/-! Literal suffix filtration. Compression acts on the complete
differential and does not split the suffix into independent cells. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable (S : List (Fin N)) (δ : Mat k A N)

/-- A tail in the chosen ordering. This only assumes closure under
nonzero outgoing entries in word incidence order. -/
def Closed : Prop := ∀ i ∈ S, ∀ j ∉ S, δ i j = 0

def keep : Mat k A N := fun i j => if i ∈ S then δ i j else 0

theorem keep_upper (h : Upper δ) : Upper (keep S δ) := by
  intro i j lt
  simp [keep,h i j lt]

theorem kept_paths (p : Closed S δ) (i j : Fin N) (hi : i ∈ S) :
    paths (keep S δ) i j = paths δ i j := by
  apply Finset.sum_congr rfl
  intro n hn
  clear hn
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [layer,layer]
    apply Finset.sum_congr rfl
    intro v _
    rw [keep,if_pos hi]
    by_cases hv : v ∈ S
    · rw [ih v hv]
    · rw [p i hi v hv,map_zero,zero_mul,zero_mul]

theorem keep_nothing (h : Upper δ) (i j : Fin N) (hi : i ∉ S) :
    paths (keep S δ) i j = if i=j then 1 else 0 := by
  rw [step _ (keep_upper S δ h) i j]
  simp only [keep,hi,if_false,map_zero,zero_mul,Finset.sum_const_zero,add_zero]

theorem kept_image (p : Closed S δ) (h : Upper δ) (F : List A → Letters k B) :
    image F (keep S δ) = keep S (image F δ) := by
  funext i j
  change image F (keep S δ) i j = if i ∈ S then image F δ i j else 0
  by_cases hi : i ∈ S
  · simp only [image,kept_paths S δ p i j hi,hi,if_true]
  · rw [image,keep_nothing S δ h _ _ hi,if_neg hi]
    split
    · rw [← word_nil,taylor_word]
    · exact map_zero _

theorem kept_mc (p : Closed S δ) (h : Upper δ) (m : Ops k A) (m0 : m [] = 0)
    (mc : curved m δ = 0) : curved m (keep S δ) = 0 := by
  rw [← image_eq _ m m0,kept_image S δ p h,image_eq δ m m0,mc]
  funext i j
  simp [keep]

theorem image_closed (p : Closed S δ) (F : List A → Letters k B) :
    Closed S (image F δ) := by
  intro i hi j hj
  by_contra ne
  obtain ⟨b,hb⟩ := Finsupp.support_nonempty_iff.mpr ne
  obtain ⟨w,hw,q,hq⟩ := image_support δ F _ _ b hb
  suffices j ∈ S from hj this
  clear hj hb ne hw hq
  induction q with
  | done => exact hi
  | edge ha _ ih =>
    apply ih
    by_contra bad
    rw [p _ hi _ bad,Finsupp.support_zero] at ha
    exact Finset.notMem_empty _ ha

#print axioms kept_image
#print axioms kept_mc

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
