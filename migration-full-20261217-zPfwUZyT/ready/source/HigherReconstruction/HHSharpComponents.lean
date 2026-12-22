import HigherReconstruction.HHSharpFree
import HigherReconstruction.HHBarGradedTotal

/-! # Coordinatewise internal grading, including infinitely many cells. -/
noncomputable section
namespace HigherReconstruction.HHSharp
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone
open scoped TensorProduct

universe u
variable {k I J Q R A V : Type u} [Field k] [Ring Q] [Algebra k Q] [Ring R] [Algebra k R]
  [AddCommGroup V] [Module k V]
  {M : Model k A R} {P : DGSide M Q}

open DGSide
namespace Free
variable (P) (w : I → ℤ)
variable [DirectSum.Decomposition P.weight]

def project (n : ℤ) : (I →₀ Q) →ₗ[k] (I →₀ Q) :=
  Finsupp.lsum k fun i => (Finsupp.lsingle i).comp (At.part P.weight (n-w i))

theorem project_apply (n : ℤ) (x : I →₀ Q) (i : I) :
    project P w n x i = At.part P.weight (n-w i) (x i) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ r s => simp only [map_add,Finsupp.add_apply,r,s]
  | single j a =>
    rw [project,Finsupp.lsum_single,LinearMap.comp_apply,Finsupp.lsingle_apply]
    by_cases e : i=j
    · subst i
      rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne e,Finsupp.single_eq_of_ne e,map_zero]

omit [DirectSum.Decomposition P.weight] in
theorem internal : DirectSum.IsInternal (weight P w) := by
  letI := P.internal.chooseDecomposition
  apply internal_of_weight_projection _ (project P w) (spans P w)
  · intro i x hx
    apply Finsupp.ext
    intro j
    rw [project_apply,At.part_hit _ (hx j)]
  · intro i j ne x hx
    apply Finsupp.ext
    intro a
    rw [project_apply,At.part_miss _ (hx a) (by omega),Finsupp.zero_apply]

end Free

end HigherReconstruction.HHSharp
