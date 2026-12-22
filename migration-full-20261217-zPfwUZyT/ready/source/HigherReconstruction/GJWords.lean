import HigherReconstruction.GRFinal
import HigherReconstruction.MoserJacobian

/-!
# Word arrays and the completed arrow-weight-one coordinates in §7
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

abbrev order (J : Type u) : J → ℕ := fun _ => 1
abbrev Valid (P : Series k J) := Graded (order J) P

def readList (k J : Type u) [Field k] : Series k J →ₗ[k] (List J → k) where
  toFun P w := P w.length w
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem eq_of_read {P Q : Series k J} (hp : Valid P) (hq : Valid Q)
    (h : readList k J P = readList k J Q) : P = Q := by
  funext n
  apply Finsupp.ext
  intro w
  by_cases he : w.length = n
  · subst n;exact congrFun h w
  · have hz : wt (order J) w ≠ n := by rw [weightLength];exact he
    rw [homogeneous_support (hp n) hz,homogeneous_support (hq n) hz]

variable [Fintype J]

def words (J : Type u) [Fintype J] : ℕ → Finset (List J)
  | 0 => {[]}
  | n+1 => Finset.univ.biUnion (fun x : J => (words J n).image (List.cons x))

theorem words_iff (w : List J) (n : ℕ) : w ∈ words J n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons a w => simp [words,ih]

def short (J : Type u) [Fintype J] (n : ℕ) : Finset (List J) :=
  (Finset.range n).biUnion (words J)

theorem short_iff (w : List J) (n : ℕ) : w ∈ short J n ↔ w.length < n := by
  simp [short,words_iff]

def pack (k J : Type u) [Field k] [Fintype J] : (List J → k) →ₗ[k] Series k J :=
  LinearMap.pi (fun n => ∑ w ∈ words J n,
    (LinearMap.proj w : (List J → k) →ₗ[k] k).smulRight (word k w))

theorem pack_apply (f : List J → k) (n : ℕ) :
    pack k J f n = ∑ w ∈ words J n, f w • word k w := by
  simp [pack,LinearMap.sum_apply]

theorem packed (f : List J → k) : Valid (pack k J f) := by
  intro n
  rw [pack_apply]
  apply Submodule.sum_mem
  intro w hw
  exact Submodule.smul_mem _ _ (word_mem _ _ ((weightLength w).trans ((words_iff w n).mp hw)))

theorem read_pack (f : List J → k) : readList k J (pack k J f) = f := by
  funext w
  change pack k J f w.length w = f w
  rw [pack_apply,Finsupp.finset_sum_apply,Finset.sum_eq_single_of_mem w
    ((words_iff w _).mpr rfl)]
  · simp [word]
  · intro y _ hy
    rw [Finsupp.smul_apply,word,Finsupp.single_eq_of_ne (Ne.symm hy),smul_zero]

theorem pack_read {P : Series k J} (h : Valid P) : pack k J (readList k J P) = P :=
  eq_of_read (packed _) h (read_pack _)

#print axioms words_iff
#print axioms short_iff
#print axioms pack_read
end HigherReconstruction.PCDual.GZ.Jacobi
