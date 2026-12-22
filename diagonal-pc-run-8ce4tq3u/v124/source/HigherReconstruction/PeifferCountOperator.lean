import HigherReconstruction.PeifferCountMatrix
/-! # The residual equations and actual point differential commute with every embedding.
The same two-row carrier represents both endpoints: the second row is
required to be zero in the ordinary (no odd generator) case. -/
noncomputable section
namespace HigherReconstruction.ContactDescent.Small
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open Characteristic.K Characteristic.K.Axis.Residual Characteristic.K.Axis.Hyper
open scoped Classical
universe u v w z
variable {k : Type u} {K : Type v} [Field k] [Field K] {I : Type w} [Fintype I]
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 3600

variable (ι : k →+* K)
def columns {I : Type*} (b : I → P k I) : I → P K I :=
  fun i => MvPowerSeries.map ι (b i)

theorem split_iff (F : P k I) (b : I → P k I) :
    Splits (MvPowerSeries.map ι F) (columns ι b) ↔ Splits F b := by
  unfold Splits columns
  refine ⟨fun h => series_injective ι ?_,fun h => ?_⟩
  · simpa only [map_sum,map_mul,MvPowerSeries.map_X] using h
  · simpa only [map_sum,map_mul,MvPowerSeries.map_X] using congrArg (MvPowerSeries.map ι) h

omit [Fintype I] in
theorem single (i : ℤ) (a : P k I) :
    periods ι I (AddMonoidAlgebra.single i a) =
      AddMonoidAlgebra.single i (MvPowerSeries.map ι a) :=
  AddMonoidAlgebra.mapRangeRingHom_single _ _ _

theorem on_D (b : I → P k I) : endom ι I (D b) = D (columns ι b) := by
  simp only [endom,DiagonalOrdinary.D,change_factorization,single,MvPowerSeries.map_X,columns]

theorem on_delta (b : I → P k I) (f : ordinary k I) :
    endom ι I (delta (D b) f) = delta (D (columns ι b)) (endom ι I f) := by
  rw [delta_apply,delta_apply,map_sub,map_mul,map_mul,on_D]
  rw [endom,change_parity]

theorem on_smul (a : k) (f : ordinary k I) :
    endom ι I (a • f) = ι a • endom ι I f := by
  change changeRing I (periods ι I) ((MvPowerSeries.C a : P k I) • f) =
    (MvPowerSeries.C (ι a) : P K I) • endom ι I f
  rw [← IsScalarTower.algebraMap_smul (Target k I) (MvPowerSeries.C a : P k I),
    ← IsScalarTower.algebraMap_smul (Target K I) (MvPowerSeries.C (ι a) : P K I),change_smul]
  have h : periods ι I (algebraMap (P k I) (Target k I) (MvPowerSeries.C a)) =
      algebraMap (P K I) (Target K I) (MvPowerSeries.C (ι a)) :=
    (single ι 0 (MvPowerSeries.C a)).trans (by rw [MvPowerSeries.map_C]; rfl)
  rw [h]
  rfl

theorem flat_smul (a : k) (f : Square.Flat k I) :
    flat ι I (a • f) = ι a • flat ι I f :=
  Prod.ext (on_smul ι _ _) (on_smul ι _ _)

theorem flat_diff (b : I → P k I) (f : Square.Flat k I) :
    flat ι I (Square.diff b f) = Square.diff (columns ι b) (flat ι I f) :=
  Prod.ext (on_delta ι _ _) (on_delta ι _ _)

theorem flat_product (f g : Square.Flat k I) :
    flat ι I (Square.product f g) = Square.product (flat ι I f) (flat ι I g) := by
  change (endom ι I (Square.product f g).1,endom ι I (Square.product f g).2) =
    Square.product (endom ι I f.1,endom ι I f.2) (endom ι I g.1,endom ι I g.2)
  simp only [Square.product,endom,map_add,map_mul,change_smul,change_parity,uPow,single,map_one]

theorem wt_iff (n : ℤ) (f : ordinary k I) :
    wt n (endom ι I f) ↔ wt n f := by
  constructor
  · intro h i j q hq
    apply series_injective ι
    rw [map_zero,← endom_apply]
    exact h i j q hq
  · intro h i j q hq
    change coeffs (endom ι I f) i j q = 0
    rw [endom_apply,h i j q hq,map_zero]

#print axioms on_delta
#print axioms flat_product
#print axioms wt_iff

end HigherReconstruction.ContactDescent.Small

