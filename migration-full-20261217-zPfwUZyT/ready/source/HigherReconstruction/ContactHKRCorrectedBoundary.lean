import HigherReconstruction.ContactHKRRightPrefix
import HigherReconstruction.ContactHKREvenShuffle

/-! Signed boundary comparison at free normalized bar generators.
The graded right face uses the prefix sign, including the mixed
period/exterior words where a cyclic sign would be wrong. -/
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR
open Finset
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.Characteristic.K.HExt
variable {k A I C : Type} [Field k] [CharZero k] [Ring A] [Algebra k A]
  [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C]

def prefixBoundary {n : ℕ} (d : C → ℤ) (v : C → A)
    (word : Fin (n+1) → C) (σ : Equiv.Perm (Fin (n+1))) : Outer k A n :=
  (∑ i : Fin n, term i.castSucc i.succ (d ∘ word) (v ∘ word)
    (prefixDegree i (d ∘ word)) (trim i (v ∘ word)) σ) +
    (early word (leftFace (k:=k) v) σ -
      parity k (∑ j : Fin n, (d (word (σ j.castSucc))-1)) • late word (rightFace v) σ)

theorem prefix_boundary {n : ℕ} (d : C → ℤ) (v : C → A)
    (word : Fin (n+1) → C)
    (swap : ∀ a b : Fin (n+1), a ≠ b → v (word b) * v (word a) =
      parity k (d (word a)*d (word b)) • (v (word a)*v (word b)))
    (once : ∀ a b : Fin (n+1), a ≠ b → Odd (d (word a)) ∨ Odd (d (word b))) :
    (divisor (k:=k) (countColor word))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)), prefixBoundary d v word σ) =
      (∑ c : C, weightedRest (k:=k) word (leftFace (k:=k) v) c) -
      (∑ c : C, prefixWeight (k:=k) word d c • weightedRest (k:=k) word (rightFace v) c) := by
  rw [show (∑ σ, prefixBoundary (k:=k) d v word σ) =
    (∑ σ : Equiv.Perm (Fin (n+1)), ∑ i : Fin n,
      term i.castSucc i.succ (d ∘ word) (v ∘ word)
        (prefixDegree i (d ∘ word)) (trim (k:=k) i (v ∘ word)) σ) +
    ((∑ σ : Equiv.Perm (Fin (n+1)), early word (leftFace (k:=k) v) σ) -
      (∑ σ : Equiv.Perm (Fin (n+1)),
        parity k (∑ j : Fin n, (d (word (σ j.castSucc))-1)) • late word (rightFace v) σ)) by
            simp only [prefixBoundary,sum_add_distrib,sum_sub_distrib]]
  rw [interior_terms_zero (d ∘ word) (v ∘ word) _ _ swap once,zero_add,smul_sub,
    normalize_multiplicity,normalized_prefix_weight (k:=k) word d (rightFace (k:=k) v)]

theorem actual_even_prefix_boundary {n : ℕ} (word : Fin (n+1) → Option I)
    (h : ∀ a b, word a = none → word b = none → a = b) :
    (divisor (k:=k) (countColor word))⁻¹ •
      (∑ σ : Equiv.Perm (Fin (n+1)),
        prefixBoundary (k:=k) axisDegree (axis k) word σ) =
      (∑ c : Option I, weightedRest (k:=k) word (leftFace (k:=k) (axis k)) c) -
      (∑ c : Option I, prefixWeight (k:=k) word axisDegree c •
        weightedRest (k:=k) word (rightFace (axis k)) c) :=
  prefix_boundary _ _ _ (fun a b _ => axis_swap (word a) (word b)) (axis_once word h)

#print axioms prefix_boundary
#print axioms actual_even_prefix_boundary
end HigherReconstruction.ContactFormal.HKR
