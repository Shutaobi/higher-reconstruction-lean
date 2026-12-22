import HigherReconstruction.GZAtom
import HigherReconstruction.GZValues
import HigherReconstruction.OGChain

/-!
# The Ginzburg presentation before deletion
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

open Ordinary
variable {q e} {V : Type u} [AddCommGroup V] [Module k V]
    {A : Discrete k V} {D : Pointed A}

/-- Genuine path coordinate generator, not a finite truncation. -/
def generator (M : Path.Model q e D) (v : I) (s : List J) : Dual k V :=
  M.b.constr k (fun p => if p.start=v ∧ p.arrows=s then (1:k) else 0)

theorem generator_apply (M : Path.Model q e D) (v : I) (s : List J) (p : q.Path) :
    generator M v s (M.b p) = if p.start=v ∧ p.arrows=s then 1 else 0 := by
  unfold generator;rw [M.b.constr_basis]

theorem generator_grade (M : Path.Model q e D) (v : I) (s : List J) :
    generator M v s ∈ A.pc.C (-(wordDegree q s:ℤ)) := by
  apply (M.path_grade _ _).mpr
  intro p hp
  rw [generator_apply,if_neg]
  intro h
  rw [h.2] at hp
  exact hp rfl

theorem generator_zero (M : Path.Model q e D) (v : I) (s : List J)
    (h : wordDegree q s = 0) : A.pc.d (generator M v s) = 0 := by
  have hz := A.pc.shift (generator_grade M v s)
  rw [h] at hz
  exact A.pc_nonpos (by decide) hz

theorem generator_select (M : Path.Model q e D) (v : I) (s : List J) :
    M.select (generator M v s) = atom q e k v s :=
  funext fun p => generator_apply M v s p.val

variable (q e) [Fintype J]

/-- Generator equations on the *original* completed model only. In
particular neither the deleted derivative nor a deleted quasi-iso
is present in this input. The degree-zero generators are automatically
closed by nonpositivity. -/
structure Equations (M : Path.Model (gamma q) e D) (W : Series k J) : Prop where
  normal : Normal q W
  d_reverse : ∀ a p, A.pc.d (generator M (q.dst a) [reverse a]) (M.b p) = gradient q W a p
  d_time : ∀ i p, A.pc.d (generator M i [time i]) (M.b p) = bracket q k Finset.univ i p

#print axioms generator_grade
#print axioms generator_zero
#print axioms generator_select
end HigherReconstruction.PCDual.GZ
