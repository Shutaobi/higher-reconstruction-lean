import HigherReconstruction.HHBarCharFiberExp

/-! Specialize a polynomial homotopy, allowing the bound on its
coefficients to depend on the whole input. This prevents replacing
the relative k[t]-linear Hochschild complex by HH(A) ⊗ k[t]. -/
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


structure PolyForm (k : Type*) [Field k] (g : A → ℤ) (p : ℤ) where
  co : ℕ → forms k g p
  finite : ∀ w, ∃ N, ∀ r ≥ N, read (co r).val w = 0

namespace PolyForm
variable (z : PolyForm k g p)

def readPolynomial (w : List A) : ℕ →₀ L k A :=
  Finsupp.onFinset (Finset.range (z.finite w).choose)
    (fun n => read (z.co n).val w) (by
      intro n h
      exact Finset.mem_range.mpr (lt_of_not_ge fun hn => h ((z.finite w).choose_spec n hn)))

def specialized (t : k) (w : List A) := Polynomial.value t (readPolynomial z w)

def partialValue (t : k) (m : ℕ) : forms k g p :=
  ∑ n ∈ Finset.range m, t^n • z.co n

theorem partial_read (t : k) (m : ℕ) (w : List A) :
    read (partialValue z t m).val w = ∑ n ∈ Finset.range m, t^n • readPolynomial z w n := by
  let lm : forms k g p →ₗ[k] L k A := {
    toFun x := read x.val w
    map_add' x y := map_add corestrict (x.val (word w)) (y.val (word w))
    map_smul' c x := map_smul corestrict c (x.val (word w)) }
  change lm (partialValue z t m) = _
  rw [partialValue,map_sum]
  exact Finset.sum_congr rfl (fun n _ => map_smul lm _ _)

theorem eventually_specialized (t : k) (w : List A) :
    ∃ N, ∀ r ≥ N, read (partialValue z t r).val w = specialized z t w := by
  obtain ⟨N,h⟩ := z.finite w
  refine ⟨N,fun r hr => ?_⟩
  rw [partial_read,specialized]
  exact (Polynomial.value_range _ _ _ (fun n hn => h n (hr.trans hn))).symm

theorem specialized_grade (t : k) :
    ArrayGraded g p (specialized z t) := by
  intro w
  obtain ⟨N,h⟩ := eventually_specialized z t w
  rw [← h N le_rfl]
  exact Form.read_grade (partialValue z t N).property w

def fiberMap (t : k) : Op k A := pack g p (specialized z t)

theorem eventually_list (t : k) (s : List (List A)) :
    ∃ N, ∀ r ≥ N, ∀ w ∈ s, read (partialValue z t r).val w = specialized z t w := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := eventually_specialized z t a
    refine ⟨max M N,fun r hr w hw => ?_⟩
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact hN r (le_trans (le_max_right M N) hr)
    · exact hM _ (le_trans (le_max_left M N) hr) w h

theorem eventually_word (t : k) (w : List A) :
    ∃ N, ∀ r ≥ N, (partialValue z t r).val (word w) = fiberMap z t (word w) := by
  obtain ⟨N,h⟩ := eventually_list z t ([]::(insertionSites w).map (fun u => u.2.1))
  refine ⟨N,fun r hr => ?_⟩
  have f : Form g p (partialValue z t r).val := (partialValue z t r).property
  rw [← f.read_pack,pack,fiberMap,pack,LinearMap.add_apply,LinearMap.add_apply,marked_word,
    marked_word,h r hr [] List.mem_cons_self]
  congr 2
  apply List.map_congr_left
  intro u hu
  rw [markAt,markAt,h r hr _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩))]

theorem eventually_value (t : k) (v : V k A) :
    ∃ N, ∀ r ≥ N, (partialValue z t r).val v = fiberMap z t v := by
  induction v using word_ind with
  | zero => exact ⟨0,by simp⟩
  | basis w => exact eventually_word z t w
  | add x y h j =>
    obtain ⟨M,h⟩ := h
    obtain ⟨N,j⟩ := j
    refine ⟨max M N,fun r hr => ?_⟩
    rw [map_add,map_add,h r (le_trans (le_max_left M N) hr),j r (le_trans (le_max_right M N) hr)]
  | smul a w h =>
    obtain ⟨M,h⟩ := h
    exact ⟨M,fun r hr => by rw [map_smul,map_smul,h r hr]⟩


theorem fiber_form (t : k) : Form g p (fiberMap z t) :=
  pack_form (specialized_grade z t)

#print axioms fiber_form
#print axioms eventually_value
end PolyForm
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
