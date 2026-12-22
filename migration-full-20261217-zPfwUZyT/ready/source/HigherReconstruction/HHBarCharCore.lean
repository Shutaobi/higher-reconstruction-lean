import HigherReconstruction.HHBarCharBody
import HigherReconstruction.HHBarCharOther

set_option linter.unusedSectionVars false

/-!
A coefficient with all omitted contractions stripped off is still
written as an endomorphism upstairs. Projecting independent letters
one by one identifies it with the genuine empty-slot corner.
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

open Car


omit [Fintype I] in
theorem pair (k : Type*) [Field k] (i : I) : Car.Pair (c (P k I) i) (rise k i) where
  cOdd := parity_contract _
  aOdd := parity_wedge _
  cc := contract_sq _
  aa := wedge_sq _
  law := by
    rw [c,rise,basicCAR,LinearMap.proj_apply,e,Pi.single_eq_same,
      CompletedDiagonalOperators.scalar,map_one]

theorem c_wipe (i j : I) : wipe k i (c (P k I) j) = c (P k I) j :=
  change_take (eraseL k i) j

theorem distinct_c (i j : I) : cut k j (c (P k I) i) = 0 := (c_good {j} i).2 j
  (Finset.mem_singleton_self _ ) |>.1

omit [Fintype I] in
theorem distinct_rise {i j : I} (h : j ≠ i) : cut k j (rise k i) = 0 := by
  rw [cut,c,rise,delta_apply,parity_wedge,Point.negmul,sub_neg_eq_add,basicCAR,
    LinearMap.proj_apply,e,Pi.single_eq_of_ne h,CompletedDiagonalOperators.scalar,map_zero]

omit [Fintype I] in
theorem distinct_lower {i j : I} (h : j ≠ i) : lower k j (c (P k I) i) = 0 :=
  Car.lower_closed (pair k i).cOdd (pair k j).aOdd (distinct_rise h.symm)

omit [Fintype I] in
theorem distinct_wedge (i j : I) : lower k j (rise k i) = 0 := by
  rw [lower,rise,rise,delta_apply,parity_wedge,Point.negmul,sub_neg_eq_add,wedge_anticommutes]

def Mode (S : Finset I) (j : I) (x : ordinary k I) : Prop :=
  if j ∈ S then Corner (c (P k I) j) (rise k j) x
  else Car.Fixed (c (P k I) j) (rise k j) x

omit [Fintype I] in
theorem mode_zero (k : Type*) [Field k] (S : Finset I) (i : I) : Mode S i (0 : ordinary k I) := by
  simp [Mode,Corner,Car.Fixed]

omit [Fintype I] in
theorem mode_add (hx : Mode S i x) (hy : Mode S i y) : Mode S i (x+y) := by
  by_cases h : i ∈ S <;> simp only [Mode,h,if_true,if_false] at *
  · exact corner_sum hx hy
  · exact ⟨by rw [map_add,hx.1,hy.1,add_zero],by rw [map_add,hx.2,hy.2,add_zero]⟩

theorem mode_smul (r : k) (hx : Mode S i x) : Mode S i (r • x) := by
  rw [coeff_smul]
  by_cases h : i ∈ S <;> simp only [Mode,h,if_true,if_false] at *
  · exact ⟨by rw [mul_smul_comm,hx.1,smul_zero],by rw [smul_mul_assoc,hx.2,smul_zero]⟩
  · exact ⟨by rw [map_smul,hx.1,smul_zero],by rw [map_smul,hx.2,smul_zero]⟩

omit [Fintype I] in
theorem mode_mul (hx : Mode S i x) (hy : Mode S i y) : Mode S i (x*y) := by
  by_cases h : i ∈ S <;> simp only [Mode,h,if_true,if_false] at *
  · exact corner_mul hx hy
  · exact ⟨common_mul hx.1 hy.1,common_mul hx.2 hy.2⟩

def core (k : Type*) [Field k] (T S : Finset I) (n : ℤ) : Submodule k (ordinary k I) where
  carrier := {x | wt n x ∧ ∀ i ∈ T, wipe k i x = x ∧ Mode S i x}
  zero_mem' := ⟨(rows k I n).zero_mem,fun i _ => ⟨map_zero _,mode_zero k S i⟩⟩
  add_mem' := by
    rintro x y ⟨hx,bx⟩ ⟨hy,by'⟩
    exact ⟨degree.add hx hy,fun i h =>
      ⟨by rw [map_add,(bx i h).1,(by' i h).1],mode_add (bx i h).2 (by' i h).2⟩⟩
  smul_mem' := by
    rintro r x ⟨hx,bx⟩
    refine ⟨?_,fun i h => ⟨by rw [wipe_smul,(bx i h).1],mode_smul _ (bx i h).2⟩⟩
    rw [coeff_smul]
    simpa only [zero_add] using degree.scalar (parameter_wt r) hx

theorem core_mul (hx : x ∈ core k T S p) (hy : y ∈ core k T S q) :
    x*y ∈ core k T S (p+q) := by
  refine ⟨degree.mul hx.1 hy.1,fun i hi => ?_⟩
  obtain ⟨a,b⟩ := hx.2 i hi
  obtain ⟨g,h⟩ := hy.2 i hi
  exact ⟨by rw [map_mul,a,g],mode_mul b h⟩

theorem body_core (k : Type*) [Field k] (T : Finset I) (n : ℤ) :
    body k T T n = core k T ∅ n := by
  apply Submodule.ext
  intro x
  constructor
  · rintro ⟨⟨h,t⟩,l⟩
    exact ⟨h,fun i hi => ⟨(t i hi).2,by
      rw [Mode,if_neg (Finset.notMem_empty i)]
      exact ⟨(t i hi).1,l i hi⟩⟩⟩
  · rintro ⟨h,t⟩
    have aux (i : I) (hi : i ∈ T) : Car.Fixed (c (P k I) i) (rise k i) x := by
      simpa only [Mode,Finset.notMem_empty,if_false] using (t i hi).2
    exact ⟨⟨h,fun i hi => ⟨(aux i hi).1,(t i hi).1⟩⟩,fun i hi => (aux i hi).2⟩

#print axioms pair
#print axioms core_mul
#print axioms body_core
end Axis
end HigherReconstruction.Characteristic.K
