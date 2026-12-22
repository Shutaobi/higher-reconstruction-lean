import HigherReconstruction.HHBarCharIndex

/-!
Different weights really are independent after evaluation as
matrices: every Laurent entry lies on exactly one weight diagonal.
Thus reasoning on matrix letters reflects actual bar equalities.
-/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

open DiagonalRegularCoefficients
namespace Axis

variable {S U : Finset I} {i : I} {x y : ordinary k I} {p q : ℤ}

open BarTriangular BarCoderivation BarDesuspension HHBarMap
namespace MatrixBar


theorem decode_gen (j : Index k T) : decode k T (Finsupp.single j 1) = value j := by
  rw [decode_single,one_smul]

theorem decode_atom (j : Index k T) (r : k) :
    decode k T (Finsupp.single j r) ∈ good k T j.1 := by
  rw [decode_single]
  exact (space k T j.1).smul_mem r (basis k T j.1 j.2).property

theorem extract (v : L k T) (a b : Leg I) (q : ℤ)
    (e : 2*q = n + len I a - len I b) :
    coeffs (decode k T (select n v)) a b q = coeffs (decode k T v) a b q := by
  induction v using Finsupp.induction_linear with
  | zero => rw [select,Finsupp.filter_zero]
  | add u v hu hv =>
    have entry (X Y : ordinary k I) :
        coeffs (X+Y) a b q = coeffs X a b q + coeffs Y a b q := by
      simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]
      rfl
    rw [show select n (u+v) = select n u + select n v from Finsupp.filter_add,
      map_add,map_add,entry,entry,hu,hv]
  | single j r =>
    by_cases h : j.1 = n
    · rw [select,Finsupp.filter_single_of_pos _ (by exact h)]
    · have hq : 2*q ≠ j.1 + len I a - len I b := by omega
      have he := (decode_atom j r).1 a b q hq
      rw [select,Finsupp.filter_single_of_neg _ (by exact h),map_zero]
      exact (show coeffs (0 : ordinary k I) a b q = 0 from by simp [coeffs]).trans he.symm

theorem injective : Function.Injective (decode k T) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro v ev
  have all (n : ℤ) : select n v = 0 := by
    obtain ⟨x,e⟩ := selected n v
    have h : x.val = 0 := by
      apply coeffs_ext
      intro a b
      apply Finsupp.ext
      intro q
      by_cases hq : 2*q = n + len I a - len I b
      · rw [← read_encode x,e,extract v a b q hq,ev]
      · exact (x.property.1 a b q hq).trans (show 0 = coeffs (0 : ordinary k I) a b q by
          simp [coeffs])
    have eq : x = 0 := Subtype.ext h
    rw [← e,eq,encode,map_zero,map_zero]
  apply Finsupp.ext
  intro a
  have h := DFunLike.congr_fun (all a.1) a
  rwa [select,Finsupp.filter_apply,if_pos rfl] at h

theorem reencode {v : L k T} (h : decode k T v ∈ good k T n) :
    encode (n:=n) (T:=T) (k:=k) ⟨_,h⟩ = v := injective (read_encode _)

theorem iff_degree {v : L k T} :
    decode k T v ∈ good k T n ↔ ∀ a ∈ v.support, a.1 = n := by
  refine ⟨?_,decode_degree v⟩
  intro h i hi
  apply homogeneous (k:=k) (T:=T) (n:=n) ⟨_,h⟩
  rwa [reencode]

#print axioms injective
#print axioms iff_degree
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
