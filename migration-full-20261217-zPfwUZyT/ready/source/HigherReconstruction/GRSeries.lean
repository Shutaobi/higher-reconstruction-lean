import HigherReconstruction.GRGraph
import HigherReconstruction.GRCopy

/-!
# The projected potential in the literal smaller alphabet
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

variable {I' J' : Type u} (r : GradedQuiver I' J')
namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem projected_cycle (n : ℕ) {p : Poly k J} (hp : p ∈ cycles q k n) :
    eraseBad (survives q e) k p ∈ (cycles r k n).map (copy k L.a) := by
  suffices cycles q k n ≤ ((cycles r k n).map (copy k L.a)).comap
      (eraseBad (survives q e) k) from this hp
  apply Submodule.span_le.mpr
  rintro _ ⟨w,hc,hl,hn,rfl⟩
  change eraseBad (survives q e) k (word k w) ∈ (cycles r k n).map (copy k L.a)
  rw [erase_word]
  split
  · next hw =>
    obtain ⟨u,rfl⟩ := (L.lifts_word w).mp hw
    rw [List.length_map] at hl
    have hne : u ≠ [] := by rintro rfl; simp at hl;omega
    exact ⟨word k u,Submodule.subset_span
      ⟨u,(L.closed hne).mp hc,hl,hn,rfl⟩,copy_word _ _⟩
  · exact Submodule.zero_mem _

theorem small_exists {W : Series k J} (hW : Normal q W) :
    ∃! U : Series k J', Normal r U ∧ ∀ n, copy k L.a (U n) = cut q e W n := by
  have h : ∀ n, ∃ p ∈ cycles r k n, copy k L.a p = cut q e W n :=
    fun n => L.projected_cycle n (hW n)
  choose U h₁ h₂ using h
  exact ⟨U,⟨h₁,h₂⟩,fun V hV => funext fun n =>
    copy_injective L.ainj ((hV.2 n).trans (h₂ n).symm)⟩

variable {W : Series k J} (h : Normal q W)

def potential : Series k J' := (L.small_exists h).choose

theorem normal : Normal r (L.potential h) := (L.small_exists h).choose_spec.1.1

theorem push (n : ℕ) : copy k L.a (L.potential h n) = cut q e W n :=
  (L.small_exists h).choose_spec.1.2 n

theorem coeff (n : ℕ) (w : List J') : L.potential h n w = W n (w.map L.a) := by
  rw [←copy_value L.ainj (L.potential h n) w,L.push h,Reduced.coeff,
    if_pos ((L.lifts_word _).mpr ⟨_,rfl⟩)]

theorem push_deriv (a : J') (n : ℕ) :
    copy k L.a (deriv k a (L.potential h n)) = deriv k (L.a a) (cut q e W n) := by
  rw [copy_deriv L.ainj,L.push]

#print axioms small_exists
#print axioms coeff
#print axioms push_deriv
end Relabel
end HigherReconstruction.PCDual.GZ
