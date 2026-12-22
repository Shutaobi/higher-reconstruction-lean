import HigherReconstruction.GRAmbient
import HigherReconstruction.GRTags

/-!
# From the avoiding-path specification to Γ on a genuine smaller quiver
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
open Ordinary

namespace Relabel
variable {q e r} (L : Relabel q e r)

variable [Fintype J] {W : Series k J} (h : Normal q W) (T : Target q e (cut q e W))

def gr := Carry.grading (L.graded.transport k) T.gr

theorem support_iff (x : (gamma r).Path → k) (n : ℤ) :
    x ∈ (L.gr T).C n ↔ ∀ p, -(wordDegree (gamma r) p.arrows:ℤ) ≠ n → x p = 0 := by
  obtain ⟨y,rfl⟩ := (L.graded.transport k).surjective x
  exact (Carry.mem _ _ _ _).trans (L.weight_iff T n y)

theorem direct : DirectSum.IsInternal (part (L.gr T)) :=
  internal (gamma r) _ (L.support_iff T)

def image [Fintype J'] : Gamma r (L.potential h) where
  gr := L.gr T
  ambient := Carry.ambient (L.graded.transport k) T.ambient (L.direct T)
  degree := L.support_iff T
  one := by
    intro p
    apply (T.one (L.graded.paths p)).trans
    change (if p.arrows.map L.graded.a = [] then (1:k) else 0) = _
    simp
  product := by
    intro x y
    obtain ⟨x,rfl⟩ := (L.graded.transport k).surjective x
    obtain ⟨y,rfl⟩ := (L.graded.transport k).surjective y
    apply (Carry.mul_apply (L.graded.transport k) T.ambient x y).trans
    rw [T.product,L.graded.multiplicative]
  normal := L.normal h
  continuous := L.graded.rows_transfer T.gr.d T.equations.continuous _
    (Carry.conjugate_apply _ _)
  d_vertex := L.d_vertex T
  d_original := L.d_original T
  d_reverse := L.d_reverse h T
  d_time := L.d_time T

def reindex [Fintype J'] : DG.Arrow T.dg (L.image h T).dg :=
  Carry.arrow (L.graded.transport k) T.ambient (L.direct T)

#print axioms direct
#print axioms image
#print axioms reindex
end Relabel
end HigherReconstruction.PCDual.GZ
