import HigherReconstruction.OneLoop
import Mathlib.Algebra.Module.BigOperators

/-!
# Realizing the line: existence as well as uniqueness

For a singleton alphabet the dth word is the unique string of length d.
The maps below identify the completed word model and the scalar Cauchy
product by actual mutually inverse coefficient maps. The model is
constructed without a characteristic hypothesis.
-/

noncomputable section
namespace HigherReconstruction.Moser.OneLoop

open Finset
variable {k X : Type*} [Field k] {i : X}

def encode (i : X) (f : ℕ → k) : Series k X :=
  fun d => f d • word k (List.replicate d i)

def decode (i : X) (P : Series k X) : ℕ → k :=
  fun d => P d (List.replicate d i)

theorem encode_valid (i : X) (f : ℕ → k) : Valid (encode i f) :=
  fun d => (homogeneous k (len X) d).smul_mem (f d)
    (word_mem _ _ (by simp))

@[simp] theorem decode_encode (i : X) (f : ℕ → k) : decode i (encode i f) = f := by
  funext d
  simp [decode, encode, word]

theorem encode_decode (hi : ∀ j, j = i) {P : Series k X} (hp : Valid P) :
    encode i (decode i P) = P := by
  funext d
  apply Finsupp.ext
  intro u
  by_cases h : u.length = d
  · have hu : u = List.replicate d i := equal_words hi u _ (by simp [h])
    rw [hu]
    simp [encode, decode, word]
  · have hu : u ≠ List.replicate d i := fun e => h (by rw [e]; simp)
    rw [homogeneous_support (hp d) (by simpa using h)]
    simp only [encode, word, Finsupp.smul_apply, Finsupp.single_eq_of_ne hu, smul_zero]

theorem encode_product (i : X) (f g : ℕ → k) :
    times (encode i f) (encode i g) = encode i (prod f g) := by
  funext d
  unfold times encode prod
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [map_smul (cat k X), LinearMap.smul_apply, map_smul, cat_word, List.replicate_append_replicate,
    mem_antidiagonal.mp hij, mul_smul]

theorem decode_product (hi : ∀ j, j = i) {P Q : Series k X} (hp : Valid P) (hq : Valid Q) :
    decode i (times P Q) = prod (decode i P) (decode i Q) := by
  exact calc
    decode i (times P Q) =
        decode i (times (encode i (decode i P)) (encode i (decode i Q))) := by
      rw [encode_decode hi hp, encode_decode hi hq]
    _ = _ := by rw [encode_product, decode_encode]

variable [Fintype X]

theorem zero_closed : ClosedIdeal (len X) (⊥ : Submodule k (Series k X)) where
  graded := by
    intro Q hq
    rw [Submodule.mem_bot] at hq
    rw [hq]
    exact valid_zero
  left := by
    intro P Q _ hq
    rw [Submodule.mem_bot] at hq ⊢
    funext d
    simp [times, hq]
  right := by
    intro P Q hp _
    rw [Submodule.mem_bot] at hp ⊢
    funext d
    simp [times, hp]
  closed := by
    intro P hp h
    have hv : ∀ Q ∈ (⊥ : Submodule k (Series k X)), Valid Q := by
      intro Q hq
      rw [Submodule.mem_bot] at hq
      rw [hq]
      exact valid_zero
    apply (Submodule.mem_bot k).mpr
    funext d
    obtain ⟨Q, hq, e⟩ := (approx_iff (w := len X) (fun _ => Nat.zero_lt_one) hv hp).mp h (d+1)
    rw [Submodule.mem_bot] at hq
    rw [← e d (Nat.lt_succ_self d), hq]

variable [DecidableEq X]

theorem zero_jac : jac (len X) (0 : Series k X) = ⊥ := by
  apply eq_bot_iff.mpr
  apply jac_le zero_closed
  intro j
  rw [Submodule.mem_bot]
  funext d
  simp [dCyc]

/-- The actual zero-potential model, not an existence field. -/
def line (k : Type*) [Field k] (hi : ∀ j, j = i) :
    Presentation (0 : Series k X) where
  q := decode i
  one := by
    funext d
    cases d with
    | zero => simp [decode, empty, word]
    | succ d => simp [decode, empty]
  add := by
    intro P Q _ _
    funext d
    simp [decode]
  smul := by
    intro a P _
    funext d
    simp [decode]
  mul := decode_product hi
  onto := fun f => ⟨encode i f, encode_valid i f, decode_encode i f⟩
  kernel := by
    intro P hp
    rw [zero_jac, Submodule.mem_bot]
    constructor
    · intro h
      rw [← encode_decode hi hp, h]
      funext d
      simp [encode]
    · rintro rfl
      rfl

/-- Existence and uniqueness under the original presentation hypothesis.
The forward direction uses characteristic zero at Euler inversion only. -/
theorem line_iff [CharZero k] {W : Series k X} (hw : Valid W) (hm : Minimal W) :
    Nonempty (Presentation W) ↔ (∃ x : X, ∀ z, z = x) ∧ W = 0 := by
  constructor
  · rintro ⟨A⟩
    exact A.unique_minimal hw hm
  · rintro ⟨⟨x, hx⟩, rfl⟩
    exact ⟨line k hx⟩

#print axioms encode_decode
#print axioms encode_product
#print axioms zero_jac
#print axioms line
#print axioms line_iff


end HigherReconstruction.Moser.OneLoop
