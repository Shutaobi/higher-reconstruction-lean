import HigherReconstruction.PeifferCountOperator
import HigherReconstruction.PeifferCountPoint
import HigherReconstruction.PeifferJetFormal
/-! # Characteristic-free base change of the actual equation data and coordinates -/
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

open ContactFormal ContactFormal.Adic ContactFormal.Series
variable (ι : k →+* K)

theorem variables_eq (k I : Type*) [Field k] [Fintype I] :
    IsLocalRing.maximalIdeal (MvPowerSeries I k) = coordIdeal k I := by
  ext x
  exact (Disk.ideal_test x).symm

theorem adic_iff (n : ℕ) (x : P k I) :
    MvPowerSeries.map ι x ∈ IsLocalRing.maximalIdeal (P K I)^n ↔
    x ∈ IsLocalRing.maximalIdeal (P k I)^n := by
  rw [variables_eq,variables_eq,coord_mem_pow_iff,coord_mem_pow_iff]
  constructor
  · intro h
    apply nat_le_order
    intro d hd
    apply ι.injective
    rw [← coeff_map,map_zero]
    exact coeff_of_lt_order (d:=d) (lt_of_lt_of_le (by exact_mod_cast hd) h)
  · intro h
    apply nat_le_order
    intro d hd
    rw [coeff_map,coeff_of_lt_order (d:=d) (lt_of_lt_of_le (by exact_mod_cast hd) h),map_zero]

theorem deep_iff (b : I → P k I) :
    HExt.Deep (columns ι b) ↔ HExt.Deep b := forall_congr' fun i => adic_iff ι 2 (b i)

theorem grade_iff (e : Bool) (n : ℤ) (x : Square.Flat k I) :
    Homogeneous e n (flat ι I x) ↔ Homogeneous e n x := by
  change (wt n (endom ι I x.1) ∧ wt (n-1) (endom ι I x.2) ∧
      (e = false → endom ι I x.2 = 0)) ↔ _
  have h : endom ι I x.2 = 0 ↔ x.2 = 0 :=
    ⟨fun a => endom_inj ι (a.trans (map_zero _).symm),fun a => by rw [a,map_zero]⟩
  rw [wt_iff,wt_iff,h]
  rfl

theorem on_sample (x : ordinary k I) (i : Leg I) (q : ℤ) :
    Side.sample Side.first (endom ι I x) i q = ι (Side.sample Side.first x i q) := by
  rw [Side.sample,Side.sample,origin_coeff,origin_coeff,endom_apply,constantCoeff_map]

theorem on_value (e : Bool) (n : ℤ) (x : Square.Flat k I) (i : Coord I e n) :
    rowValue e n (flat ι I x) i = ι (rowValue e n x i) := by
  cases e
  · exact on_sample ι x.1 _ _
  · cases i
    · exact on_sample ι x.1 _ _
    · exact on_sample ι x.2 _ _

theorem flat_unit :
    flat ι I (1,0) = (1,0) := Prod.ext (map_one (endom ι I)) (map_zero (endom ι I))

theorem Cover.columns (b : I → P k I) : Cover (fun L : Subfield k =>
    ∃ b₀, Small.columns L.subtype b₀ = b) := by
  refine Cover.imp (Cover.all (P := fun i (L : Subfield k) =>
    ∃ y, MvPowerSeries.map L.subtype y = b i) (fun _ => Cover.series _)) ?_
  intro L h
  choose c hc using h
  exact ⟨c,funext hc⟩

#print axioms deep_iff
#print axioms on_value
#print axioms Cover.columns

end HigherReconstruction.ContactDescent.Small

