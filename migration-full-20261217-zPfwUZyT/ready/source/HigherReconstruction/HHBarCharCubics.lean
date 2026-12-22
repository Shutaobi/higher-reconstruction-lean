import HigherReconstruction.HHBarCharMatrixPath

/-!
Cubicity is not a supplied assumption on a Hochschild class. First
derive an induction principle on the actual Laurent coefficient
of W in the third power of the omitted exterior ideal.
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


variable {u v : End k I} {m : ℕ}
set_option maxHeartbeats 1100000

omit [DecidableEq I] in
theorem contraction_wt (i : T) : wt 1 (contract (omitted0 k T i)) :=
  c_wt (A:=k) i.val

theorem exterior_wt (w : List T) :
    wt (w.length : ℤ) (Point.mono (omitted0 k T) w) := by
  induction w with
  | nil =>
    rw [Point.mono_nil]
    have e : wt 0 (small k I (1 : ordinary k I)) := small_wt (good_one (k:=k) T).1
    rw [map_one] at e
    exact e
  | cons i w h =>
    rw [Point.mono_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_comm]
    exact degree.mul (contraction_wt i) h

def part (w : List T) (q : ℤ) (r : k) : End k I :=
  (AddMonoidAlgebra.single q r : Periodic k) • Point.mono (omitted0 k T) w

theorem part_wt (w : List T) (q : ℤ) (r : k) :
    wt (2*q+(w.length:ℤ)) (part w q r) :=
  degree.scalar (DiagonalWeights.Mono.single _ _ rfl) (exterior_wt w)

omit [Fintype I] [DecidableEq I] in
theorem part_central (w : List T) (q : ℤ) (r : k) : part w q r ∈ central k T :=
  (central k T).smul_mem (cube_central (Point.mono_mem _ w (n:=0) (Nat.zero_le _))) _

section
variable (P : End k I → Prop) (n : ℤ)

def Focus (x : End k I) : Prop :=
  ∃ y, P y ∧ wt n y ∧ ∀ i j q,
    2*q = n + weight (Fintype.card I) i - weight (Fintype.card I) j →
      coeffs y i j q = coeffs x i j q

omit [DecidableEq I] in
theorem focus_actual {x : End k I} (h : Focus P n x) (hx : wt n x) : P x := by
  obtain ⟨y,hy,gy,e⟩ := h
  have f : y = x := by
    apply coeffs_ext
    intro i j
    ext q
    by_cases hq : 2*q = n + weight (Fintype.card I) i - weight (Fintype.card I) j
    · exact e i j q hq
    · exact (gy i j q hq).trans (hx i j q hq).symm
  rwa [←f]

omit [DecidableEq I] in
theorem focus_zero (h : P 0) : Focus P n 0 := ⟨0,h,degree.zero _ _ _,fun _ _ _ _ => rfl⟩

omit [DecidableEq I] in
theorem focus_add (h : ∀ a b, P a → P b → P (a+b))
    (hu : Focus P n u) (hv : Focus P n v) : Focus P n (u+v) := by
  obtain ⟨x,hx,gx,ex⟩ := hu
  obtain ⟨y,hy,gy,ey⟩ := hv
  refine ⟨x+y,h _ _ hx hy,degree.add gx gy,?_⟩
  intro i j q hq
  have plus (U V : End k I) : coeffs (U+V) i j q = coeffs U i j q + coeffs V i j q := by
    simp only [coeffs,LinearMap.add_apply,map_add,Finsupp.add_apply]
    rfl
  rw [plus,plus,ex _ _ _ hq,ey _ _ _ hq]

theorem part_induction (hu : u ∈ Point.E (omitted0 k T) m) (hd : wt n u)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (word : ∀ (w : List T) (q : ℤ) (r : k),
      m ≤ w.length → 2*q+(w.length:ℤ)=n → P (part w q r)) : P u := by
  have h : ∀ s : Periodic k, Focus P n (s • u) := by
    clear hd
    induction hu using Submodule.span_induction with
    | zero => intro s; rw [smul_zero]; exact focus_zero _ _ zero
    | add _ _ _ _ x y => intro s; rw [smul_add]; exact focus_add _ _ add (x s) (y s)
    | smul r x _ g => intro s; rw [smul_smul]; exact g _
    | mem y hy =>
      obtain ⟨w,hw,rfl⟩ := hy
      intro s
      have e : s = ∑ q ∈ s.support, (AddMonoidAlgebra.single q (s q) : Periodic k) :=
        (Finsupp.sum_single s).symm
      rw [e,Finset.sum_smul]
      generalize s.support = S
      induction S using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; exact focus_zero _ _ zero
      | @insert j l hj ih =>
        rw [Finset.sum_insert hj]
        apply focus_add _ _ add _ ih
        have g := part_wt w j (s j)
        by_cases eq : 2*j+(w.length:ℤ)=n
        · rw [eq] at g
          exact ⟨_,word w j (s j) hw eq,g,fun _ _ _ _ => rfl⟩
        refine ⟨0,zero,degree.zero _ _ _,?_⟩
        intro i j' q hq
        rw [show coeffs (0 : End k I) i j' = 0 from by simp [coeffs],Finsupp.zero_apply]
        exact (g i j' q (by omega)).symm
  have e := h 1
  rw [one_smul] at e
  exact focus_actual _ _ e hd

end

#print axioms part_wt
#print axioms part_induction
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
