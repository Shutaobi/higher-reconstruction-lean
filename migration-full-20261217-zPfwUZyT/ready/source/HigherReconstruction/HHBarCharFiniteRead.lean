import HigherReconstruction.HHBarCharPairCycle
import HigherReconstruction.HHBarCharPolynomial

/-!
Polynomial specialization in each Taylor coefficient of the restrictions.
We do not interchange a product over arbitrary arities with k[t].
-/
noncomputable section
namespace HigherReconstruction.Characteristic.DiagonalBar
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
open scoped TensorProduct
variable {k A : Type*} [Field k] {g : A → ℤ} {p q n : ℤ}
set_option maxHeartbeats 640000


namespace Prism
variable {D : RawDG k g}

variable {W : Odd D} (z : Relative W p) (E : StrictUnit D)


def wordPath (k : Type*) [Field k] (i : Bool) (w : List A) : Path k A :=
  w.map fun a => (letter₀ k a,i)

theorem mono_wordPath (i : Bool) (w : List A) : Mono i (wordPath k i w) := by
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  rfl

theorem tensor_wordPath (i : Bool) (w : List A) : tensor (wordPath k i w) = word w := by
  induction w with
  | nil => exact word_nil.symm
  | cons a w h =>
    change tensor ((letter₀ k a,i)::wordPath k i w) = _
    rw [tensor_cons,h,letter₀,letter_single,one_smul,← word_append]
    rfl

theorem read_finite (i : Bool) (w : List A) :
    ∃ N, ∀ r ≥ N, read (z.restriction i r).val w = 0 := by
  obtain ⟨N,h⟩ := z.finite i (wordPath k i w)
  refine ⟨N,fun r hr => ?_⟩
  have e := z.agrees i r _ (mono_wordPath (k:=k) i w)
  rw [tensor_wordPath] at e
  exact e.symm.trans (h r hr)

def readPolynomial (i : Bool) (w : List A) : ℕ →₀ L k A :=
  Finsupp.onFinset (Finset.range (read_finite z i w).choose)
    (fun n => read (z.restriction i n).val w) (by
      intro n h
      exact Finset.mem_range.mpr (lt_of_not_ge fun hn => h ((read_finite z i w).choose_spec n hn)))

def specialized (i : Bool) (t : k) (w : List A) := Polynomial.value t (readPolynomial z i w)

def partialValue (i : Bool) (t : k) (m : ℕ) : D.bar.cycles p :=
  ∑ n ∈ Finset.range m, t^n • z.restriction i n

theorem partial_read (i : Bool) (t : k) (m : ℕ) (w : List A) :
    read (partialValue z i t m).val w = ∑ n ∈ Finset.range m, t^n • readPolynomial z i w n := by
  let lm : D.bar.cycles p →ₗ[k] L k A := {
    toFun x := read x.val w
    map_add' x y := map_add corestrict (x.val (word w)) (y.val (word w))
    map_smul' c x := map_smul corestrict c (x.val (word w)) }
  change lm (partialValue z i t m) = _
  rw [partialValue,map_sum]
  exact Finset.sum_congr rfl (fun n _ => map_smul lm _ _)

theorem eventually_specialized (i : Bool) (t : k) (w : List A) :
    ∃ N, ∀ r ≥ N, read (partialValue z i t r).val w = specialized z i t w := by
  obtain ⟨N,h⟩ := read_finite z i w
  refine ⟨N,fun r hr => ?_⟩
  rw [partial_read,specialized]
  exact (Polynomial.value_range _ _ _ (fun n hn => h n (hr.trans hn))).symm

theorem specialized_grade (i : Bool) (t : k) :
    ArrayGraded g p (specialized z i t) := by
  intro w
  obtain ⟨N,h⟩ := eventually_specialized z i t w
  rw [← h N le_rfl]
  exact Form.read_grade (partialValue z i t N).property.1 w

#print axioms read_finite
#print axioms specialized_grade
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
