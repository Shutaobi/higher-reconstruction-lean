import HigherReconstruction.HHAngularEdgeCompiler

/-!
# Reflect the full bar square through one *graded* linear chart change

This uses the entire unrolled operation, including its binary term.
An ungraded equivalence of vector spaces would not suffice.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Unary.Taylor
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
  HigherReconstruction.BarNormalizedDefect
variable {k I J : Type*} [Field k]
set_option maxHeartbeats 980000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 6800

theorem reflect_square (u : Letters k I ≃ₗ[k] Letters k J) {g : I → ℤ} {g' : J → ℤ}
    (s : List I → Letters k I) (t : List J → Letters k J)
    (deg : ∀ i j, j ∈ (u (Finsupp.single i 1)).support → g' j = g i)
    (actual : transfer u t = s)
    (h : (insertionBar g s).comp (insertionBar g s) = 0) :
    (insertionBar g' t).comp (insertionBar g' t) = 0 := by
  rw [←actual,←conjugate_eq u t deg] at h
  apply LinearMap.ext
  intro x
  have a := LinearMap.congr_fun h ((diagonalIso u).symm x)
  simp only [conjugate,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply,LinearMap.zero_apply] at a
  exact (map_eq_zero_iff _ (diagonalIso u).symm.injective).mp a

#print axioms reflect_square
end HigherReconstruction.Characteristic.K.HExt.Unary.Taylor

namespace HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarDesuspension
  HigherReconstruction.HHBarMap HigherReconstruction.BarMarked
universe z
variable {K : Type z} [Field K] {k I J : Type} [Field k] [CharZero k]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (G : Geometry K k) (T : Palette k I) (R : Palette k J)
  (L : Unary.Strict (evenWeights k I) (evenWeights k J))
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 210000
set_option maxRecDepth 7600

/-- Neither the measure nor the per-arity integrated rows are changed.
The Laurent multiplier is included in normalized L. -/
theorem full_operation (g : MvPowerSeries J k) :
    Unary.Taylor.transfer (Unary.Taylor.linear T.evenFrame R.evenFrame L)
      (operations R ((G.family R).actual g) false) =
      operations T ((G.family T).actual (normalized L g)) false := by
  rw [operation_transfer,finite_graph]
  have e := G.recipe.transformed_actual _ _ (G.reads T) (G.reads R) L g
  rw [transformed] at e
  rw [e]

theorem reflect_operation (g : MvPowerSeries J k)
    (h : let t := operations T ((G.family T).actual (normalized L g)) false
         (insertionBar (wt false T.g) t).comp (insertionBar (wt false T.g) t) = 0) :
    let s := operations R ((G.family R).actual g) false
    (insertionBar (wt false R.g) s).comp (insertionBar (wt false R.g) s) = 0 :=
  Unary.Taylor.reflect_square _ _ _ (Unary.Taylor.linear_weight T.evenFrame R.evenFrame L)
    (G.full_operation T R L g) h

#print axioms full_operation
#print axioms reflect_operation
end HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry

