import HigherReconstruction.HHBarCharFiniteRead

/-!
The specialized Taylor map is a genuine cocycle, not a formal value
of an infinite series in the discrete Hochschild complex. It agrees
locally with finite sums on any fixed input and on its differential.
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


def fiberMap (i : Bool) (t : k) : Op k A := pack g p (specialized z i t)

theorem eventually_list (i : Bool) (t : k) (s : List (List A)) :
    ∃ N, ∀ r ≥ N, ∀ w ∈ s, read (partialValue z i t r).val w = specialized z i t w := by
  induction s with
  | nil => exact ⟨0,by simp⟩
  | cons a s ih =>
    obtain ⟨M,hM⟩ := ih
    obtain ⟨N,hN⟩ := eventually_specialized z i t a
    refine ⟨max M N,fun r hr w hw => ?_⟩
    rcases List.mem_cons.mp hw with h | h
    · rw [h]; exact hN r (le_trans (le_max_right M N) hr)
    · exact hM _ (le_trans (le_max_left M N) hr) w h

theorem eventually_word (i : Bool) (t : k) (w : List A) :
    ∃ N, ∀ r ≥ N, (partialValue z i t r).val (word w) = fiberMap z i t (word w) := by
  obtain ⟨N,h⟩ := eventually_list z i t ([]::(insertionSites w).map (fun u => u.2.1))
  refine ⟨N,fun r hr => ?_⟩
  have f : Form g p (partialValue z i t r).val := (partialValue z i t r).property.1
  rw [← f.read_pack,pack,fiberMap,pack,LinearMap.add_apply,LinearMap.add_apply,marked_word,
    marked_word,h r hr [] List.mem_cons_self]
  congr 2
  apply List.map_congr_left
  intro u hu
  rw [markAt,markAt,h r hr _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩))]

theorem eventually_value (i : Bool) (t : k) (v : V k A) :
    ∃ N, ∀ r ≥ N, (partialValue z i t r).val v = fiberMap z i t v := by
  induction v using word_ind with
  | zero => exact ⟨0,by simp⟩
  | basis w => exact eventually_word z i t w
  | add x y h j =>
    obtain ⟨M,h⟩ := h
    obtain ⟨N,j⟩ := j
    refine ⟨max M N,fun r hr => ?_⟩
    rw [map_add,map_add,h r (le_trans (le_max_left M N) hr),j r (le_trans (le_max_right M N) hr)]
  | smul a w h =>
    obtain ⟨M,h⟩ := h
    exact ⟨M,fun r hr => by rw [map_smul,map_smul,h r hr]⟩

def fiber (i : Bool) (t : k) : D.bar.cycles p := by
  refine ⟨fiberMap z i t,pack_form (specialized_grade z i t),?_⟩
  change D.bar.diff p (fiberMap z i t) = 0
  apply LinearMap.ext
  intro v
  obtain ⟨M,hM⟩ := eventually_value z i t v
  obtain ⟨N,hN⟩ := eventually_value z i t (D.bar.b v)
  let r := max M N
  have h : D.bar.diff p (partialValue z i t r).val = 0 := (partialValue z i t r).property.2
  have e := LinearMap.congr_fun h v
  rw [AlgebraBar.diff_eq,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    LinearMap.comp_apply,hM r (le_max_left _ _),hN r (le_max_right _ _)] at e
  exact e

theorem fiber_read (i : Bool) (t : k) :
    read (fiber z i t).val = specialized z i t := pack_read _ _ _

#print axioms fiber
#print axioms fiber_read
end Prism
end HigherReconstruction.Characteristic.DiagonalBar
