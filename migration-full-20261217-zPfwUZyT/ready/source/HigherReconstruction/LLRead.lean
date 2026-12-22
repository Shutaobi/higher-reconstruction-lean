import HigherReconstruction.LLDecomp
/-! Read the cogenerator of the triangular path system, and express
all Taylor evaluations by the actual finite matrix contractions. -/

noncomputable section
namespace HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
open BarTriangular BarVariation BarCoderivation BarMarked HHBarMap
open scoped Classical TensorProduct
universe u v w z
variable {k : Type u} [Field k] {A : Type v} {B : Type w} {N : ℕ}
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 5400

variable (δ : Mat k A N)

theorem cogenerator (a : Letters k A) : corestrict (letter a) = a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | single a r => simp only [letter_single,map_smul,corestrict_word,Finsupp.smul_single',mul_one]

theorem first (h : Upper δ) (i j : Fin N) : corestrict (paths δ i j) = δ i j := by
  have one : corestrict (1 : Words k A) = 0 := corestrict_word []
  have e (v : Fin N) :
      corestrict (letter (δ i v) * paths δ v j) = if v = j then δ i j else 0 := by
    rw [step δ h v j,mul_add,Finset.mul_sum,map_add,map_sum]
    have kill (t : Fin N) :
        corestrict (letter (δ i v) * (letter (δ v t) * paths δ t j)) = 0 :=
      corestrict_atLeast_two (atLeast_mul (atLeast_letter _)
        (atLeast_mul (atLeast_letter _) (atLeast_zero _)))
    simp only [kill,Finset.sum_const_zero,add_zero]
    by_cases q : v=j <;> simp [q,cogenerator]
  rw [step δ h i j,map_add,map_sum]
  simp only [e,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  by_cases q : i=j <;> simp [q,one]

theorem evaluate_layer (F : List A → Letters k A) (f : F [] = 0)
    (n : ℕ) (i j : Fin N) (w : List A) :
    taylor F (word w * layer δ n i j) = contract F (List.replicate n δ) i j w := by
  induction n generalizing i w with
  | zero =>
    simp only [layer,List.replicate_zero,contract]
    by_cases e : i=j
    · simp only [e,if_true,mul_one,taylor_word]
      cases w <;> simp [f]
    · simp [e]
  | succ n ih =>
    simp only [layer,Finset.mul_sum,map_sum,List.replicate_succ,contract]
    apply Finset.sum_congr rfl
    intro v _
    have aux (a : Letters k A) :
        taylor F (word w * (letter a * layer δ n v j)) =
          Finsupp.linearCombination k
            (fun c => contract F (List.replicate n δ) v j (w ++ [c])) a := by
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add,add_mul,mul_add,map_add,map_add,hx,hy]
      | single c r =>
        rw [letter_single,smul_mul_assoc,mul_smul_comm,map_smul,← mul_assoc,← word_append,
          ih,Finsupp.linearCombination_single]
    exact aux _

theorem image_eq (F : List A → Letters k A) (f : F [] = 0) :
    image F δ = curved F δ := by
  funext i j
  rw [image,paths,map_sum,curved]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  simpa only [word_nil,one_mul] using evaluate_layer δ F f n i j []

#print axioms first
#print axioms image_eq

end HigherReconstruction.ContactDescent.Small.SelectedCells.FiniteTw
end
