import HigherReconstruction.HHBarSmithDisc
noncomputable section
namespace HigherReconstruction.Characteristic.Unfold.Smith
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
open MvPowerSeries
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000
variable {k A B I U V W : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid U] [AddCommMonoid V] [AddCommMonoid W]
    {α β : I →₀ ℕ}
namespace Pack
/-! Fibres of the free monoid over the commutative exponent monoid.
The multiplicities in a coefficient come from ordered words, not
from permutations chosen by a normalized symmetrizer. -/
def wt (l : List I) : I →₀ ℕ := (l.map fun i => Finsupp.single i (1:ℕ)).sum
theorem wt_append (l r : List I) : wt (l++r) = wt l + wt r := by
  rw [wt,List.map_append,List.sum_append]
  rfl

theorem wt_index {n : ℕ} (a : Fin n → I) : wt (List.ofFn a) = ind a := by
  rw [wt,List.map_ofFn,List.sum_ofFn]
  rfl

theorem wt_length (l : List I) : (wt l).degree = l.length := by
  have e := wt_index l.get
  rw [List.ofFn_get] at e
  rw [e,ind_degree]

def words (α : I →₀ ℕ) : Finset (List I) :=
  ((Finset.univ : Finset (Fin α.degree → I)).filter (fun a => α = ind a)).image List.ofFn

theorem mem_words {w : List I} : w ∈ words α ↔ wt w = α := by
  rw [words,Finset.mem_image]
  constructor
  · rintro ⟨a,h,rfl⟩
    exact (wt_index _).trans (Finset.mem_filter.mp h).2.symm
  · intro e
    have q : ∃ a : Fin α.degree → I, List.ofFn a = w := by
      rw [← e,wt_length]
      exact ⟨w.get,List.ofFn_get w⟩
    obtain ⟨a,rfl⟩ := q
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm.trans (wt_index a)⟩,rfl⟩

theorem words_zero : words (0 : I →₀ ℕ) = {[]} := by
  ext w
  rw [mem_words,Finset.mem_singleton]
  constructor
  · intro h
    apply List.length_eq_zero_iff.mp
    rw [← wt_length,h,Finsupp.degree_zero]
  · rintro rfl
    rfl

def collect (α : I →₀ ℕ) (f : List I → U) : U := ∑ w ∈ words α, f w

theorem enumerate (α : I →₀ ℕ) (f : List I → U) :
    collect α f = ∑ a : Fin α.degree → I, if α = ind a then f (List.ofFn a) else 0 := by
  rw [collect,words,Finset.sum_image (fun _ _ _ _ e => List.ofFn_injective e),
    Finset.sum_filter]

theorem start (f : List I → U) : collect 0 f = f [] := by rw [collect,words_zero,Finset.sum_singleton]

#print axioms mem_words
#print axioms enumerate
end Pack
end HigherReconstruction.Characteristic.Unfold.Smith
