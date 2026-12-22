import HigherReconstruction.GZReduced

/-!
# Projection of the actual differential, not just a coefficient identity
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

variable {q e} {V : Type u} [AddCommGroup V] [Module k V]
    {A : Discrete k V} {D : Pointed A} [Fintype J]
    {M : Path.Model (gamma q) e D} {W : Series k J}

namespace Equations

theorem projected (F : Equations q e M W) :
    Reduced q e (cut q e W) M.differential where
  normal := cut_normal q e F.normal
  fixed := cut_idem q e W
  continuous := rows M
  derivation := leibniz _ _ M
  d_vertex := by
    intro i _
    rw [←generator_select M,M.differential_select,generator_zero M i [] rfl,map_zero]
  d_original := by
    intro a _
    rw [←generator_select M,M.differential_select,
      generator_zero M (q.src a) [original a] rfl,map_zero]
  d_reverse := by
    intro a _
    rw [←generator_select M,M.differential_select]
    funext p
    exact (F.d_reverse a p.val).trans (gradient_miss q e F.normal a p)
  d_time := by
    intro i _
    rw [←generator_select M,M.differential_select]
    funext p
    exact (F.d_time i p.val).trans (bracket_miss q e Finset.univ i p)

theorem existsUnique (F : Equations q e M W) :
    ∃! d, Reduced q e (cut q e W) d :=
  ⟨M.differential,F.projected,fun _ hd => hd.unique F.projected⟩

theorem square (F : Equations q e M W) {d : Module.End k (Paths q e → k)}
    (hd : Reduced q e (cut q e W) d) (x : Paths q e → k) :
    d (d x) = 0 := by
  rw [hd.unique F.projected]
  exact M.deleted.sq x

#print axioms projected
#print axioms existsUnique
#print axioms square
end Equations
end HigherReconstruction.PCDual.GZ
