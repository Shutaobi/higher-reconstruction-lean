import HigherReconstruction.GRCarry
import HigherReconstruction.GRSmall

/-!
# All four differential formulas after conjugation onto the literal subquiver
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

variable [Fintype J] {W : Series k J} (h : Normal q W) (T : Target q e (cut q e W))

def diff := Carry.conjugate (L.graded.transport k) T.gr.d

theorem d_vertex (i : I') : L.diff T (monomial (gamma r) k i []) = 0 := by
  rw [diff,← L.graded.atom_image,Carry.conjugate_apply]
  exact (congrArg (L.graded.transport k)
    (T.equations.d_vertex _ (L.vertex i))).trans (map_zero _)

theorem d_original (x : J') :
    L.diff T (monomial (gamma r) k (r.src x) [original x]) = 0 := by
  rw [diff,← L.graded.atom_image,Carry.conjugate_apply]
  change L.graded.transport k
    (T.gr.d (atom (gamma q) e k (L.v (r.src x)) [original (L.a x)])) = 0
  rw [← L.src,T.equations.d_original _ (L.arrow x),map_zero]

theorem d_reverse (x : J') :
    L.diff T (monomial (gamma r) k (r.dst x) [reverse x]) = gradient r (L.potential h) x := by
  rw [diff,← L.graded.atom_image,Carry.conjugate_apply]
  change L.graded.transport k
    (T.gr.d (atom (gamma q) e k (L.v (r.dst x)) [reverse (L.a x)])) = _
  rw [←L.dst,T.equations.d_reverse _ (L.arrow x)]
  exact funext (L.gradient_small h x)

theorem d_time [Fintype J'] (i : I') :
    L.diff T (monomial (gamma r) k i [time i]) = bracket r k Finset.univ i := by
  rw [diff,← L.graded.atom_image,Carry.conjugate_apply]
  change L.graded.transport k
    (T.gr.d (atom (gamma q) e k (L.v i) [time (L.v i)])) = _
  rw [T.equations.d_time _ (L.vertex i)]
  exact funext (L.bracket_small i)

#print axioms d_vertex
#print axioms d_original
#print axioms d_reverse
#print axioms d_time
end Relabel
end HigherReconstruction.PCDual.GZ
