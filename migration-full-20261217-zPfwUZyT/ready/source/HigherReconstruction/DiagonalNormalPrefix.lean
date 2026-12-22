import HigherReconstruction.DiagonalNormalFaces
/-! Graded normalized bar resolution of the ordinary diagonal.
All outer tensors are unrotated; k-linear maps are not required to be continuous. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open scoped TensorProduct
open Finset HigherReconstruction.ContactFormal.OddLaurent
    HigherReconstruction.ContactFormal.BarAdjacent
variable {k A : Type} [Field k] [Ring A] [Algebra k A] {n : ℕ}
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 125000

/-- In the *unrotated* A-bimodule the right face uses the suspended prefix,
not the Koszul sign for rotating the final input past this prefix. -/
def finish (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) : Outer k A n :=
  parity k (width (lead e)) • term 1 (lead v) (v (Fin.last n))

def start (v : Fin (n+1) → A) : Outer k A n := term (v 0) (rest v) 1

def faces (e : Fin (n+1) → ℤ) (v : Fin (n+1) → A) : Outer k A n :=
  (∑ i : Fin n, signedMerge e v i) + (start v - finish e v)

def drag (n : ℕ) (x : A) : Outer k A n →ₗ[k] Outer k A (n+1) :=
  (insertAt n 1).comp (left n x)

theorem drag_term (x a b : A) (w : Fin n → A) :
    drag (k:=k) n x (term a w b) =
      term 1 (Fin.cons (x*a) w : Fin (n+1) → A) b := by
  rw [drag,LinearMap.comp_apply,left_term,insert_term]

theorem merge_zero (e : Fin (n+2) → ℤ) (v : Fin (n+2) → A) :
    signedMerge (k:=k) e v 0 = parity k (e 0 - 1) • drag n (v 0) (start (rest v)) := by
  have h : pre e 0 = 0 := by simp [pre]
  rw [merge_form,h,zero_add,collapse_head,start,drag_term]
  rfl

theorem merge_next (e : Fin (n+2) → ℤ) (v : Fin (n+2) → A) (i : Fin n) :
    signedMerge (k:=k) e v i.succ =
      parity k (e 0-1) • drag n (v 0) (signedMerge (rest e) (rest v) i) := by
  rw [merge_form,merge_form,collapse_tail,pre_tail,map_smul,drag_term,mul_one,smul_smul,
    ← parity_add,show e i.succ.castSucc = rest e i.castSucc by rfl,
    show e 0-1+pre (rest e) i + rest e i.castSucc-1 =
      e 0-1 + (pre (rest e) i + rest e i.castSucc-1) by ring]

theorem finish_next (e : Fin (n+2) → ℤ) (v : Fin (n+2) → A) :
    finish (k:=k) e v = parity k (e 0-1) • drag n (v 0) (finish (rest e) (rest v)) := by
  rw [finish,finish,lead_tail e,width_cons,parity_add,lead_tail v,map_smul,drag_term,
    mul_one,smul_smul]
  rfl

theorem faces_next (e : Fin (n+2) → ℤ) (v : Fin (n+2) → A) :
    faces (k:=k) e v =
      start v + parity k (e 0-1) • drag n (v 0) (faces (rest e) (rest v)) := by
  rw [faces,faces,Fin.sum_univ_succ,merge_zero,finish_next]
  simp only [merge_next,← Finset.smul_sum,← map_sum,map_add,map_sub,smul_add,smul_sub]
  abel

#print axioms merge_next
#print axioms finish_next
#print axioms faces_next
end HigherReconstruction.ContactFormal.NormalizedBar.Resolution
