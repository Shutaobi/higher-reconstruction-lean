import HigherReconstruction.GRProduct
import HigherReconstruction.GRValues
import HigherReconstruction.GRRows

/-!
# Completed Ginzburg algebra, directly on an ordinary quiver with potential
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

def monomial (k : Type u) [Field k] (i : I) (s : List J) (p : q.Path) : k :=
  if p.start=i ∧ p.arrows=s then 1 else 0

/-- This specification uses only the quiver and potential themselves.
It has no deleted vertex or reference to a larger alphabet. -/
structure Gamma [Fintype J] (W : Series k J) where
  gr : Grading k ((gamma q).Path → k)
  ambient : Ambient gr
  degree : ∀ x n, x ∈ gr.C n ↔ ∀ p, -(wordDegree (gamma q) p.arrows:ℤ) ≠ n → x p = 0
  one : ∀ p, ambient.unit p = if p.arrows=[] then 1 else 0
  product : ∀ x y, ambient.mul x y = convolution (gamma q) x y
  normal : Normal q W
  continuous : Rows gr.d
  d_vertex : ∀ i, gr.d (monomial (gamma q) k i []) = 0
  d_original : ∀ a, gr.d (monomial (gamma q) k (q.src a) [original a]) = 0
  d_reverse : ∀ a, gr.d (monomial (gamma q) k (q.dst a) [reverse a]) = gradient q W a
  d_time : ∀ i, gr.d (monomial (gamma q) k i [time i]) = bracket q k Finset.univ i

def Gamma.dg [Fintype J] {q : GradedQuiver I J} {W : Series k J} (G : Gamma q W) : DG k := G.ambient.dg

namespace Relabel
variable {q e r} (L : Relabel q e r)

theorem atom_image (k : Type u) [Field k] (i : I') (s : List J') :
    L.transport k (atom q e k (L.v i) (s.map L.a)) = monomial r k i s :=
  L.transport_atom _ _

theorem weight_iff [Fintype J] {W : Series k J} (T : Target q e W)
    (n : ℤ) (x : Paths q e → k) :
    x ∈ T.gr.C n ↔ ∀ p : (gamma r).Path, -(wordDegree (gamma r) p.arrows:ℤ) ≠ n →
      L.graded.transport k x p = 0 := by
  rw [T.degree]
  constructor
  · intro h p hp
    apply h (L.graded.paths p)
    change -(wordDegree (gamma q) (p.arrows.map L.graded.a):ℤ) ≠ n
    rwa [L.degree]
  · intro h p hp
    obtain ⟨u,rfl⟩ := L.graded.paths.surjective p
    change -(wordDegree (gamma q) (u.arrows.map L.graded.a):ℤ) ≠ n at hp
    rw [L.degree] at hp
    exact h u hp

#print axioms Gamma.dg
#print axioms atom_image
#print axioms weight_iff
end Relabel
end HigherReconstruction.PCDual.GZ
