import HigherReconstruction.LLMC
/-! Only actual paths made of supported entries enter a Taylor image.
This is stronger than boundedness by the padded matrix size. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable (δ : Mat k A N) (F : List A → Letters k B)

inductive Walk (δ : Mat k A N) : Fin N → Fin N → List A → Prop
  | done (i : Fin N) : Walk δ i i []
  | edge {i v j : Fin N} {a : A} {l : List A}
      (ha : a ∈ (δ i v).support) (p : Walk δ v j l) : Walk δ i j (a::l)

theorem prepend (w : List A) (a : Letters k A) (x : Words k A) :
    taylor F (word w * (letter a * x)) =
      Finsupp.linearCombination k (fun c => taylor F (word (w ++ [c]) * x)) a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,add_mul,mul_add,map_add,map_add,hx,hy]
  | single c r =>
    rw [letter_single,smul_mul_assoc,mul_smul_comm,map_smul,← mul_assoc,← word_append,
      Finsupp.linearCombination_single]

theorem image_mem (i j : Fin N) (P : Submodule k (Letters k B))
    (ok : ∀ w, w ≠ [] → Walk δ i j w → F w ∈ P) : image F δ i j ∈ P := by
  have pass (n : ℕ) (v : Fin N) (w : List A)
      (e : ∀ l, Walk δ v j l → taylor F (word (w ++ l)) ∈ P) :
      taylor F (word w * layer δ n v j) ∈ P := by
    induction n generalizing v w with
    | zero =>
      rw [layer]
      by_cases hv : v=j
      · subst v
        simpa using e [] (.done j)
      · simp [hv]
    | succ n ih =>
      rw [layer,Finset.mul_sum,map_sum]
      refine P.sum_mem fun a _ => ?_
      rw [prepend]
      apply combination_mem
      intro b hb
      refine ih a (w++[b]) ?_
      intro l hl
      simpa only [List.append_assoc,List.singleton_append] using e (b::l) (.edge hb hl)
  rw [image,paths,map_sum]
  refine P.sum_mem fun n _ => ?_
  rw [← one_mul (layer δ n i j),← word_nil]
  refine pass n i [] ?_
  intro l hl
  rw [List.nil_append,taylor_word]
  cases l with
  | nil => exact P.zero_mem
  | cons a l => exact ok _ (by simp) hl

theorem image_support (i j : Fin N) (b : B)
    (hb : b ∈ (image F δ i j).support) :
    ∃ w, w ≠ [] ∧ Walk δ i j w ∧ b ∈ (F w).support := by
  let P : Set B := {c | ∃ w, w ≠ [] ∧ Walk δ i j w ∧ c ∈ (F w).support}
  have ok := image_mem δ F i j (Finsupp.supported k k P) (fun w hw p =>
    (Finsupp.mem_supported k (F w)).mpr fun _ hc => ⟨w,hw,p,hc⟩)
  exact (Finsupp.mem_supported k (image F δ i j)).mp ok hb

#print axioms image_support

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
