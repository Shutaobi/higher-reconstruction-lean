import HigherReconstruction.DiagonalBRTVSYStalkStageAction
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Unnormalized coface compatibility on the actual stalk tower

The inputs are arbitrary lists of represented letters of a fixed length,
and the cochain is any linear map on the literal reduced tensor carrier.
The signed sum here has not yet been descended through its input letters.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericRaw

open scoped BigOperators TensorProduct

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {M N : Coh R}

abbrev RowAt (M N : Coh R) (n t : ℕ) := stage k M n →ₗ[k] stage k N t

def insert (M : Coh R) (n : ℕ) (r : R) : stage k M n →ₗ[k] stage k M (n + 1) :=
  TensorProduct.mk k (Reduced k R) (stage k M n) (letter k r)

def prepend (n t : ℕ) : RowAt k M N n t →ₗ[k] RowAt k M N (n + 1) (t + 1) :=
  LinearMap.lTensorHom (Reduced k R)

theorem prepend_pure (n t : ℕ) (g : RowAt k M N n t) (r : R) (x : stage k M n) :
    prepend k n t g (insert k M n r x) = insert k N t r (g x) := rfl

/-- Read a raw tuple in the same left-nested reduced tensor carrier. -/
def pack (M : Coh R) : (n : ℕ) → (Fin n → R) → stage k M 0 →ₗ[k] stage k M n
  | 0, _ => LinearMap.id
  | n + 1, w => (insert k M n (w 0)).comp (pack M n (Fin.tail w))

theorem pack_succ (M : Coh R) (n : ℕ) (w : Fin (n + 1) → R) (x : stage k M 0) :
    pack k M (n + 1) w x = insert k M n (w 0) (pack k M n (Fin.tail w) x) := rfl

theorem pack_cons (M : Coh R) (n : ℕ) (r : R) (w : Fin n → R) (x : stage k M 0) :
    pack k M (n + 1) (Fin.cons r w) x = insert k M n r (pack k M n w x) := by
  rw [pack_succ, Fin.cons_zero, Fin.tail_cons]

/-- Merge the letter at i with the one immediately following it.
The length index decreases independently of the position. -/
def merge : (n : ℕ) → Fin n → (Fin (n + 1) → R) → Fin n → R
  | 0, i, _ => Fin.elim0 i
  | n + 1, i, w =>
      Fin.cases (Fin.cons (w 0 * (Fin.tail w) 0) (Fin.tail (Fin.tail w)))
        (fun j => Fin.cons (w 0) (merge n j (Fin.tail w))) i

theorem merge_zero_cons (n : ℕ) (r : R) (w : Fin (n + 1) → R) :
    merge (n + 1) 0 (Fin.cons r w) = Fin.cons (r * w 0) (Fin.tail w) := by
  simp [merge]

theorem merge_succ_cons (n : ℕ) (i : Fin n) (r : R) (w : Fin (n + 1) → R) :
    merge (n + 1) i.succ (Fin.cons r w) = Fin.cons r (merge n i w) := by
  simp [merge]

/-- The last face acts on the original stalk by the last raw letter,
leaving all preceding letters in order. -/
def actedWord (M : Coh R) :
    (n : ℕ) → (Fin (n + 1) → R) → stage k M 0 →ₗ[k] stage k M n
  | 0, w => action k M (w 0)
  | n + 1, w => (insert k M n (w 0)).comp (actedWord M n (Fin.tail w))

theorem actedWord_cons (M : Coh R) (n : ℕ) (r : R) (w : Fin (n + 1) → R)
    (x : stage k M 0) :
    actedWord k M (n + 1) (Fin.cons r w) x = insert k M n r (actedWord k M n w x) := by
  simp only [actedWord, Fin.cons_zero, Fin.tail_cons, LinearMap.comp_apply]

def eps (j : ℕ) : k := (-1 : k) ^ j

theorem eps_zero : eps k 0 = 1 := pow_zero _

theorem eps_succ (j : ℕ) : eps k (j + 1) = -eps k j := by
  simp only [eps, pow_succ, mul_neg, mul_one]

private def front (n t : ℕ) (g : RowAt k M N n t) (w : Fin (n + 1) → R)
    (x : stage k M 0) : stage k N t :=
  StalkStages.acts k N t (w 0) (g (pack k M n (Fin.tail w) x))

private def middle (n t : ℕ) (g : RowAt k M N n t) (w : Fin (n + 1) → R)
    (x : stage k M 0) (i : Fin n) : stage k N t :=
  g (pack k M n (merge n i w) x)

private def right (n t : ℕ) (g : RowAt k M N n t) (w : Fin (n + 1) → R)
    (x : stage k M 0) : stage k N t :=
  g (actedWord k M n w x)

/-- The actual unnormalized baseline signs (-,+,-,...). Only the sum,
not its individual summands, is to descend through scalar-unit letters. -/
def raw (n t : ℕ) (g : RowAt k M N n t) (w : Fin (n + 1) → R)
    (x : stage k M 0) : stage k N t :=
  -(front k n t g w x) +
    (∑ i : Fin n, eps k i.val • middle k n t g w x i) +
    eps k n • right k n t g w x

/-- With unsigned left tensor insertion the baseline anticommutes.
The new front merge is separated by the actual Fin sum. The successor
inner indices and the last face each change the sign once. -/
theorem raw_prepend (n t : ℕ) (g : RowAt k M N n t) (r : R)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    raw k (n + 1) (t + 1) (prepend k n t g) (Fin.cons r w) x =
      -(insert k N t r (raw k n t g w x)) := by
  let G : RowAt k M N (n + 1) (t + 1) := prepend k n t g
  let L : stage k N t →ₗ[k] stage k N (t + 1) := insert k N t r
  change raw k (n + 1) (t + 1) G (Fin.cons r w) x = -(L (raw k n t g w x))
  have HG (a : R) (y : stage k M n) :
      G (insert k M n a y) = insert k N t a (g y) :=
    prepend_pure k n t g a y
  have hFront :
      -(front k (n + 1) (t + 1) G (Fin.cons r w) x) +
        middle k (n + 1) (t + 1) G (Fin.cons r w) x 0 = L (front k n t g w x) := by
    unfold front middle
    rw [Fin.cons_zero, Fin.tail_cons, merge_zero_cons, pack_cons, pack_succ]
    simp only [HG]
    exact StalkStages.front_merge k N t r (w 0) (g (pack k M n (Fin.tail w) x))
  have hMiddle (i : Fin n) :
      middle k (n + 1) (t + 1) G (Fin.cons r w) x i.succ =
        L (middle k n t g w x i) := by
    unfold middle
    rw [merge_succ_cons, pack_cons]
    exact HG r _
  have hRight :
      right k (n + 1) (t + 1) G (Fin.cons r w) x = L (right k n t g w x) := by
    unfold right
    rw [actedWord_cons]
    exact HG r _
  have hSum :
      (∑ i : Fin n, eps k i.succ.val • middle k (n + 1) (t + 1) G (Fin.cons r w) x i.succ) =
        -(L (∑ i : Fin n, eps k i.val • middle k n t g w x i)) := by
    calc
      _ = ∑ i : Fin n, -(L (eps k i.val • middle k n t g w x i)) := by
          refine Finset.sum_congr rfl (fun i _ => ?_)
          rw [Fin.val_succ, eps_succ, hMiddle, neg_smul, map_smul]
      _ = _ := by rw [Finset.sum_neg_distrib, map_sum]
  have hLast :
      eps k (n + 1) • right k (n + 1) (t + 1) G (Fin.cons r w) x =
        -(L (eps k n • right k n t g w x)) := by
    rw [eps_succ, hRight, neg_smul, map_smul]
  calc
    _ = ((-(front k (n + 1) (t + 1) G (Fin.cons r w) x) +
          middle k (n + 1) (t + 1) G (Fin.cons r w) x 0) +
          (∑ i : Fin n, eps k i.succ.val • middle k (n + 1) (t + 1) G (Fin.cons r w) x i.succ)) +
          eps k (n + 1) • right k (n + 1) (t + 1) G (Fin.cons r w) x := by
      simp only [raw, Fin.sum_univ_succ, Fin.val_zero, eps_zero, one_smul, add_assoc]
    _ = _ := by
      rw [hFront, hSum, hLast]
      simp only [raw, map_add, map_neg]
      abel

#print axioms merge_zero_cons
#print axioms merge_succ_cons
#print axioms raw_prepend

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericRaw
end
