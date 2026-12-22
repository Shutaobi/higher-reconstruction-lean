import HigherReconstruction.PeifferCountSeries
import HigherReconstruction.DiagonalOrdinaryFrame
import HigherReconstruction.DiagonalSupertrace
import HigherReconstruction.HHBarCharHExtCompare

/-! # Ordinary matrix coefficients on the residual point.
Laurent series here are *finite* Laurent sums with power-series coefficients. -/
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
def periods (I : Type*) : Target k I →+* Target K I :=
  AddMonoidAlgebra.mapRangeRingHom ℤ (MvPowerSeries.map ι)
def endom (I : Type*) [Fintype I] : ordinary k I →+* ordinary K I :=
  changeRing I (periods ι I)
def flat (I : Type*) [Fintype I] : Square.Flat k I →+ Square.Flat K I :=
  (endom ι I).toAddMonoidHom.prodMap (endom ι I).toAddMonoidHom

omit [Fintype I] in
theorem periods_apply (f : Target k I) (i : ℤ) :
    periods ι I f i = MvPowerSeries.map ι (f i) := by
  rw [periods,AddMonoidAlgebra.mapRangeRingHom_apply]

theorem endom_apply (f : ordinary k I) (i j : Leg I) (q : ℤ) :
    coeffs (endom ι I f) i j q = MvPowerSeries.map ι (coeffs f i j q) := by
  rw [endom,change_coeffs,periods_apply]

theorem endom_inj : Function.Injective (endom ι I) := by
  intro x y h
  apply coeffs_ext
  intro i j
  exact Finsupp.ext fun q => series_injective ι <|
    (endom_apply ι x i j q).symm.trans (by rw [h,endom_apply])

theorem flat_inj : Function.Injective (flat ι I) :=
  fun _ _ h => Prod.ext (endom_inj ι (congrArg Prod.fst h)) (endom_inj ι (congrArg Prod.snd h))

namespace Cover
theorem laurent (x : Target k I) : Cover (fun L : Subfield k => ∃ y,
    periods L.subtype I y = x) := by
  refine imp (all (P := fun q (L : Subfield k) =>
    ∃ y, MvPowerSeries.map L.subtype y = x q) (fun q => series _)) ?_
  intro L h
  obtain ⟨y,hy⟩ := lift_rows (MvPowerSeries.map L.subtype) (map_zero _)
    (series_injective _) x h
  exact ⟨y,Finsupp.ext fun q => by rw [periods_apply]; exact DFunLike.congr_fun hy q⟩

theorem matrix (x : ordinary k I) : Cover (fun L : Subfield k => ∃ y,
    endom L.subtype I y = x) := by
  refine imp (all (P := fun ij : Leg I × Leg I => fun L : Subfield k =>
    ∃ y, periods L.subtype I y = coeffs x ij.1 ij.2) (fun _ => laurent _)) ?_
  intro L h
  choose y hy using h
  let t : Matrix (Leg I) (Leg I) (Target L I) := fun i j => y (i,j)
  let e := LinearMap.toMatrixAlgEquiv (exteriorPiBasis (Target L I) I)
  refine ⟨e.symm t,coeffs_ext fun i j => ?_⟩
  have eh : coeffs (e.symm t) i j = y (i,j) := by
    rw [coeffs,← LinearMap.toMatrixAlgEquiv_apply]
    change e (e.symm t) i j = t i j
    rw [AlgEquiv.apply_symm_apply]
  rw [endom,change_coeffs,eh]
  exact hy (i,j)

theorem pair (x : Square.Flat k I) : Cover (fun L : Subfield k => ∃ y,
    flat L.subtype I y = x) := by
  refine imp ((matrix x.1).both (matrix x.2)) ?_
  rintro L ⟨⟨y,hy⟩,⟨z,hz⟩⟩
  exact ⟨(y,z),Prod.ext hy hz⟩

#print axioms pair
#print axioms flat_inj
end Cover

end HigherReconstruction.ContactDescent.Small

