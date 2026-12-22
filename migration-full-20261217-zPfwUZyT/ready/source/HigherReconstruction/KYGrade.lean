import HigherReconstruction.KYUnpack

/-!
# Homogeneous components on the completed word presentation
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.Moser
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree sumCuts_add sumCuts_mul_left sumCuts_mul_right)
open scoped TensorProduct Classical
universe u
variable {k J : Type u} [Field k]

namespace KY
open Chain Substitution
variable {K L : Type u} [Fintype J] [Fintype K] [Fintype L]

variable {W : Series k J} (G : Gamma (bouquet J) W)

def degree (n : ℤ) : Submodule k (Big k J) :=
  (G.gr.C n).comap (unpack k J).toLinearMap

theorem degree_mem (x : Big k J) (n : ℤ) : x ∈ degree G n ↔ unpack k J x ∈ G.gr.C n := Iff.rfl

theorem degree_iff (x : Big k J) (n : ℤ) :
    x ∈ degree G n ↔ ∀ w, -(wtG w : ℤ) ≠ n → c k w x = 0 := by
  rw [degree_mem,G.degree]
  exact ⟨fun h w => h (path w),fun h p => h p.arrows⟩

theorem one_degree : (1 : Big k J) ∈ degree G 0 := by
  rw [degree_mem,unpack_one]
  exact G.ambient.one_mem

theorem mul_degree {n m : ℤ} {x y : Big k J} (hx : x ∈ degree G n) (hy : y ∈ degree G m) :
    x*y ∈ degree G (n+m) := by
  rw [degree_mem,unpack_mul G]
  exact G.ambient.weight ((degree_mem G _ _).mp hx) ((degree_mem G _ _).mp hy)

theorem mono_degree (w : List (Tag J)) : mono k w ∈ degree G (-(wtG w:ℤ)) := by
  rw [degree_mem,unpack_mono]
  exact delta_grade G w

theorem letter_degree (a : Tag J) : letter k a ∈ degree G (-((graph J).deg a:ℤ)) := by
  rw [←mono_letter]
  exact mono_degree G [a]

theorem degree_limit {n : ℤ} (x : Big k J)
    (h : ∀ m, ∃ y ∈ degree G n, Van m (x-y)) : x ∈ degree G n := by
  rw [degree_iff]
  intro w hw
  obtain ⟨y,hy,hv⟩ := h (w.length+1)
  have he := hv w (Nat.lt_succ_self _)
  rwa [map_sub,(degree_iff G _ _).mp hy _ hw,sub_zero] at he

theorem incl_degree (x : Free k J) : incl k J x ∈ degree G 0 := by
  apply degree_limit
  intro n
  refine ⟨incl k J (Chain.truncate n x),?_,?_⟩
  · rw [Chain.truncate,map_sum]
    apply Submodule.sum_mem
    intro w _
    rw [map_smul,incl,rename_mono]
    apply Submodule.smul_mem
    have h := mono_degree G (w.map original)
    rw [wt_orig] at h
    exact h
  · rw [←map_sub]
    exact order_map _ (truncate_close _ _)

theorem rev_degree (a : J) : rev k a ∈ degree G (-1) := letter_degree G (reverse a)

#print axioms degree_iff
#print axioms incl_degree
end KY
end HigherReconstruction.PCDual.GZ.Jacobi
