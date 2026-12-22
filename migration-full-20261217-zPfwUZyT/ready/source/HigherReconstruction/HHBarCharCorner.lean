import HigherReconstruction.HHBarCharCore

/-! The one-letter CAR corner is a graded algebra isomorphism on
the constrained subspaces, not just a dimension comparison. -/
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


abbrev projector (k : Type*) [Field k] (i : I) := c (P k I) i * rise k i

omit [Fintype I] in
theorem fresh (hi : i ∉ S) (h : Mode S i x) : Car.Fixed (c (P k I) i) (rise k i) x := by
  rwa [Mode,if_neg hi] at h

omit [Fintype I] in
theorem occupied (h : Mode (insert i S) i x) : Corner (c (P k I) i) (rise k i) x := by
  rwa [Mode,if_pos (Finset.mem_insert_self _ _)] at h

theorem mode_project (hi : i ∉ S) (j : I) (h : Mode S j x) :
    Mode (insert i S) j (projector k i * x) := by
  by_cases hj : j = i
  · subst j
    rw [Mode,if_pos (Finset.mem_insert_self _ _)]
    exact (pair k i).project (fresh hi h)
  · unfold Mode at h ⊢
    simp only [Finset.mem_insert,hj,false_or]
    by_cases hu : j ∈ S
    · rw [if_pos hu] at h ⊢
      exact other_project (pair k i) (distinct_c i j) (distinct_rise hj) h
    · rw [if_neg hu] at h ⊢
      exact ⟨common_mul (common_mul (distinct_c i j) (distinct_rise hj)) h.1,
        common_mul (common_mul (distinct_lower hj) (distinct_wedge i j)) h.2⟩

theorem mode_extend (hi : i ∉ S) (j : I) (h : Mode (insert i S) j x) :
    Mode S j (Car.extend (c (P k I) i) (rise k i) x) := by
  by_cases hj : j = i
  · subst j
    rw [Mode,if_neg hi]
    exact (pair k i).extension (occupied h)
  · unfold Mode at h ⊢
    simp only [Finset.mem_insert,hj,false_or] at h
    by_cases hu : j ∈ S
    · rw [if_pos hu] at h ⊢
      exact other_extension (pair k i) (pair k j) (distinct_rise hj) (distinct_lower hj) h
    · rw [if_neg hu] at h ⊢
      exact ⟨common_lift (pair k j).cOdd (distinct_c i j) (distinct_rise hj) h.1,
        common_lift (pair k j).aOdd (distinct_lower hj) (distinct_wedge i j) h.2⟩

theorem core_project (hi : i ∉ S) (hx : x ∈ core k T S n) :
    projector k i * x ∈ core k T (insert i S) n := by
  refine ⟨?_,?_⟩
  · have he := degree.mul (degree.mul (c_wt (A:=P k I) i) (axis_grade i)) hx.1
    rw [show (1:ℤ)+(-1)+n=n by omega] at he
    exact he
  · intro j hj
    obtain ⟨w,e⟩ := hx.2 j hj
    exact ⟨by rw [projector,map_mul,map_mul,c_wipe,wipe_rise,w],mode_project hi j e⟩

theorem core_extend (hi : i ∉ S) (hx : x ∈ core k T (insert i S) n) :
    Car.extend (c (P k I) i) (rise k i) x ∈ core k T S n := by
  refine ⟨?_,?_⟩
  · have he := degree.mul (degree.mul (axis_grade i) (parity_wt n x hx.1)) (c_wt (A:=P k I) i)
    rw [show (-1:ℤ)+n+1=n by omega] at he
    exact degree.add hx.1 he
  · intro j hj
    obtain ⟨w,e⟩ := hx.2 j hj
    have h : wipe k j (parity x) = parity (wipe k j x) := change_parity _ _
    exact ⟨by rw [Car.extend,map_add,map_mul,map_mul,h,w,wipe_rise,c_wipe],mode_extend hi j e⟩

def project (k : Type*) [Field k] (hi : i ∈ T) (hn : i ∉ S) (n : ℤ) :
    core k T S n ≃ₗ[k] core k T (insert i S) n where
  toFun z := ⟨_,core_project hn z.property⟩
  invFun z := ⟨_,core_extend hn z.property⟩
  left_inv z := Subtype.ext ((pair k i).restore (fresh hn (z.property.2 i hi).2))
  right_inv z := Subtype.ext ((pair k i).project_extension (occupied (z.property.2 i hi).2))
  map_add' z w := Subtype.ext (mul_add (projector k i) z.val w.val)
  map_smul' a z := Subtype.ext (mul_smul_comm (parameter I a) (projector k i) z.val)

theorem project_mul (hi : i ∈ T) (hn : i ∉ S) (z : core k T S p) (w : core k T S q) :
    (project k hi hn (p+q) ⟨_,core_mul z.property w.property⟩).val =
    (project k hi hn p z).val * (project k hi hn q w).val :=
  ((pair k i).product (fresh hn (z.property.2 i hi).2) w.val).symm

#print axioms project
#print axioms project_mul
end Axis
end HigherReconstruction.Characteristic.K
