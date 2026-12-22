import HigherReconstruction.HHBarCharHit

/-! Passing from an ordinary Laurent subalgebra to each graded part:
a finite sum of homogeneous values cannot cancel a component against
a different degree. This is proved on every actual matrix coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K
open MvPowerSeries FormalDiagonalHessian FormalDiagonalSubstitution CompletedDiagonalOperators
open CompletedDiagonalFormal CompletedDiagonalSpecialization
open DiagonalWeights DiagonalCurved DiagonalRect DiagonalExterior ExteriorFiniteBasis
open DiagonalMixed DiagonalScalar DiagonalTower DiagonalOrdinary

universe u v w
variable {k : Type u} {I : Type v} {J : Type w} [Field k] [Fintype I] [DecidableEq I]
    {b : I → P k I}
open DiagonalRight DiagonalPhi DiagonalTensor DiagonalDGA DiagonalEnriched DiagonalComparison
  DiagonalClasses DiagonalEnd DiagonalResidue DiagonalAction
open CompletedMixedCoordinates CorrectedCycleLifts CompletedDiagonalCliffordMap
variable [CharZero k] {F : P k I} {n : ℤ}
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 125000
open CompletedDiagonalSymbol CompletedDiagonalEquiv EndDiagonalTwoSymbols CorrectedLiftProduct
  KoszulExteriorCone
variable {T : Finset I}
open FormalCoordinateErasure FormalSeriesPartial

variable (hb : Splits F b) (W : Resolution (diagonalModule hb)) {m : ℤ}
  {X Y : End k I}


inductive Covered (hb : Splits F b) (W : Resolution (diagonalModule hb)) : End k I → Prop where
  | hit {n X} : Hit hb W n X → Covered hb W X
  | add {X Y} : Covered hb W X → Covered hb W Y → Covered hb W (X+Y)

namespace Covered
variable {hb W}
omit [DecidableEq I] in
theorem zero : Covered hb W 0 := .hit (Hit.zero (n:=0))

omit [DecidableEq I] in
theorem mul (h : Covered hb W X) (g : Covered hb W Y) : Covered hb W (X*Y) := by
  induction h with
  | @hit n A ha =>
    induction g with
    | hit hy => exact .hit (ha.mul hy)
    | add _ _ hy hz => rw [mul_add]; exact .add hy hz
  | add _ _ hx hy => rw [add_mul]; exact .add hx hy

omit [DecidableEq I] in
theorem sum {J : Type*} (s : Finset J) (f : J → End k I)
    (h : ∀ j, Covered hb W (f j)) : Covered hb W (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert j s hj hs => rw [Finset.sum_insert hj]; exact .add (h j) hs

omit [DecidableEq I] in
theorem focus (h : Covered hb W X) (n : ℤ) :
    ∃ Y, Hit hb W n Y ∧ ∀ i j q,
      2*q = n + weight (Fintype.card I) i - weight (Fintype.card I) j →
        coeffs Y i j q = coeffs X i j q := by
  induction h with
  | @hit m Y hy =>
    by_cases e : m = n
    · subst m; exact ⟨Y,hy,fun _ _ _ _ => rfl⟩
    · refine ⟨0,Hit.zero,?_⟩
      intro i j q hq
      have u := hy.homogeneous i j q (by omega)
      rw [show coeffs (0 : End k I) i j = 0 from by simp [coeffs],Finsupp.zero_apply]
      exact u.symm
  | @add A B _ _ ia ib =>
    obtain ⟨Y,hy,ey⟩ := ia
    obtain ⟨Z,hz,ez⟩ := ib
    refine ⟨Y+Z,hy.add hz,?_⟩
    intro i j q hq
    have addEq (U V : End k I) : coeffs (U+V) i j q = coeffs U i j q + coeffs V i j q := by
      simp only [coeffs, LinearMap.add_apply, map_add,Finsupp.add_apply]
      rfl
    rw [addEq,addEq,ey i j q hq,ez i j q hq]

omit [DecidableEq I] in
theorem homogeneous (h : Covered hb W X) (g : wt n X) : Hit hb W n X := by
  obtain ⟨Y,hy,e⟩ := h.focus n
  have eq : Y = X := by
    apply coeffs_ext
    intro i j
    ext q
    by_cases hq : 2*q = n + weight (Fintype.card I) i - weight (Fintype.card I) j
    · exact e i j q hq
    · exact (hy.homogeneous i j q hq).trans (g i j q hq).symm
  rwa [←eq]

omit [DecidableEq I] in
theorem generated
    (coefficients : ∀ q : ℤ, ∀ c : k, Hit hb W (2*q) (scalar (AddMonoidAlgebra.single q c : Periodic k)))
    (directions : ∀ j ∈ T, Hit hb W 1 (Residual.take (Periodic k) j))
    (h : X ∈ central k T) : Covered hb W X := by
  unfold central at h
  induction h using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    exact .hit (directions _ hi)
  | algebraMap r =>
    have decomp : r = ∑ q ∈ r.support, (AddMonoidAlgebra.single q (r q) : Periodic k) :=
      (Finsupp.sum_single r).symm
    rw [decomp,map_sum]
    exact sum _ _ fun q => .hit (coefficients q (r q))
  | add _ _ _ _ h g => exact .add h g
  | mul _ _ _ _ h g => exact h.mul g

end Covered

#print axioms Covered.generated
#print axioms Covered.homogeneous
end HigherReconstruction.Characteristic.K
