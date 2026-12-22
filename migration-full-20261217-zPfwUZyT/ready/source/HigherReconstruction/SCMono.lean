import HigherReconstruction.KYFormal

/-!
# Word-level tests for minimality and weighted homogeneity
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Jacobi.Single
open HigherReconstruction.Moser
open HigherReconstruction.Moser.AffineZariski
open HigherReconstruction.Moser.InverseLimit (AffineNullstellensatz)
open Chain Weights
open scoped Classical
variable {k J K : Type} [Field k]

abbrev A := Bool
abbrev x : A := false
abbrev y : A := true

def weights (p q : ℕ) (b : A) : ℕ := if b then q else p

theorem positive_weights {p q : ℕ} (hp : 0 < p) (hq : 0 < q) : ∀ a, 0 < weights p q a := by
  rintro (_|_)
  · exact hp
  · exact hq

theorem weight_y (p q n : ℕ) :
    wt (weights p q) (List.replicate n y) = n*q := by
  induction n with
  | zero => simp [wt]
  | succ n ih =>
    rw [List.replicate_succ,wt,ih,Nat.succ_mul,add_comm]
    rfl

def bare (x : Free k J) : Series k J := (asFormal x).val

theorem mono_weight (k : Type) [Field k] (w : J → ℕ) {u : List J} {m : ℕ}
    (h : wt w u = m) : Pure w (bare (mono k u)) m := by
  intro d hd n
  change trace k J (coeffScale w (fun a => if a=d then 1 else 0)
    (put u.length (word k u) n)) = 0
  rw [put_at]
  split
  · rw [coeffScale_word,h,if_neg (Ne.symm hd),zero_smul,map_zero]
  · rw [map_zero,map_zero]

theorem add_weight {w : J → ℕ} {u v : Free k J} {m : ℕ}
    (h : Pure w (bare u) m) (g : Pure w (bare v) m) : Pure w (bare (u+v)) m := by
  intro d hd n
  let s := coeffScale w (fun a => if a=d then (1:k) else 0)
  change trace k J (s (bare u n + bare v n)) = 0
  rw [map_add,map_add]
  exact (congrArg₂ (·+·) (h d hd n) (g d hd n)).trans (zero_add _)

theorem scalar_weight {w : J → ℕ} {u : Free k J} {m : ℕ}
    (h : Pure w (bare u) m) (a : k) : Pure w (bare (a • u)) m := by
  intro d hd n
  let s := coeffScale w (fun j => if j=d then (1:k) else 0)
  change trace k J (s (a • bare u n)) = 0
  rw [map_smul,map_smul]
  exact (congrArg (a • ·) (h d hd n)).trans (smul_zero _)

theorem van_mono (k : Type) [Field k] {u : List J} {n : ℕ}
    (h : n ≤ u.length) : Van n (mono k u) := by
  intro v hv
  rw [mono_eval,if_neg]
  intro he
  exact (Nat.not_lt_of_le h) (he ▸ hv)

#print axioms weight_y
#print axioms scalar_weight
#print axioms van_mono
end HigherReconstruction.PCDual.GZ.Jacobi.Single
