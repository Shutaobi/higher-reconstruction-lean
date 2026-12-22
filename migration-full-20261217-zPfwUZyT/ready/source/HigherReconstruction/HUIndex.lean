import HigherReconstruction.HUFlip
import HigherReconstruction.D5GeoDrop

/-!
# Laurent chart: regrouping coefficients of transverse monomials
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.GenericChart
open IsLocalRing Singular V Section Chart GenericDoubleRoot
open FiniteQuotient.Recognition.Periodic.Series
open scoped Classical
open MvPowerSeries (X C coeff constantCoeff)
local instance : Fintype V := Fintype.ofList [t,y,z,x] (by intro i; cases i <;> simp)
local instance : Fintype Axis := Fintype.ofList [Axis.x,Axis.u,Axis.z] (by intro i; cases i <;> simp)
universe u
variable {K : Type u} [Field K] (c : K)
local notation "𝕋" => (X t : S K)
local notation "𝕏" => (X x : S K)
set_option maxRecDepth 4800
set_option maxHeartbeats 1500000



def reindex : Option Axis ≃ V where
  toFun
    | none => t
    | some .x => x
    | some .u => y
    | some .z => z
  invFun
    | t => none
    | x => some .x
    | y => some .u
    | z => some .z
  left_inv := by rintro (_|(_|_|_)) <;> rfl
  right_inv := by rintro (_|_|_|_) <;> rfl

abbrev splitIndex := separateIndex reindex
abbrev CoeffRing (K : Type u) := Ring3 (PowerSeries K)


abbrev coefficients : S K ≃+* CoeffRing K := Inner.coefficients splitIndex

theorem coefficient (f : S K) (n : ℕ) (d : Axis →₀ ℕ) :
    PowerSeries.coeff n (MvPowerSeries.coeff d (coefficients f)) =
      MvPowerSeries.coeff (splitIndex.symm (n,d)) f :=
  Inner.coefficient splitIndex f n d

theorem support_t (n : ℕ) : splitIndex.symm (n,0) = Finsupp.single t n := by
  change pack reindex (n,0) = _
  apply Finsupp.ext
  rintro (_|_|_|_) <;> simp [pack,reindex]

theorem support_other (j : Axis) :
    splitIndex.symm (0,Finsupp.single j 1) = Finsupp.single (reindex (some j)) 1 := by
  change pack reindex (0,Finsupp.single j 1) = _
  apply Finsupp.ext
  intro i
  cases i <;> cases j <;> simp [pack,reindex]

theorem coefficient_X (j : Axis) :
    coefficients (X (reindex (some j)) : S K) = X j := by
  apply MvPowerSeries.ext
  intro d
  apply PowerSeries.ext
  intro n
  rw [coefficient,MvPowerSeries.coeff_X,MvPowerSeries.coeff_X,← support_other]
  simp only [splitIndex.symm.injective.eq_iff,Prod.mk.injEq]
  by_cases h : d = Finsupp.single j 1
  · simp [h,PowerSeries.coeff_one]
  · simp [h]

theorem constantCoeff_t (a : O K) : constantCoeff (coefficients (axis a)) = a := by
  apply PowerSeries.ext
  intro n
  rw [←MvPowerSeries.coeff_zero_eq_constantCoeff_apply,coefficient,support_t,axis_coeff]

#print axioms coefficient
#print axioms support_other
#print axioms coefficient_X
#print axioms constantCoeff_t
end HigherReconstruction.D5Contact.Formal.Geometry.GenericChart

