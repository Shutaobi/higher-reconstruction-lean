import HigherReconstruction.HHBarCharCubics
import HigherReconstruction.HHBarCharInsertAction
import HigherReconstruction.HHBarCharLeftAction

/-!
The actual exterior filtration on cochain symbols, enlarged by the
Hochschild boundaries. The increasing loss of exterior degree is read
on concrete matrix endomorphisms, not inferred from a supplied cup.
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


open DiagonalBar (Co symbol)
open DiagonalBar.Ordered (exacts shifted_exact insert_symbol insert_apply)
variable [CharZero k] (ad : Adapted T b)
variable {m n l : ℕ} {r s t : ℤ} {a c : L k T} {f : Co k (Index k T)}
set_option maxHeartbeats 1400000

def Carries (m : ℕ) (s : ℤ) (a : L k T) : Prop :=
  ∃ u ∈ Point.E (omitted0 k T) m, wt (s+1) u ∧ decode k T a = includeC k I u

theorem Carries.strict (ha : Carries m s a) :
    put g s a ∈ (source ad).bar.cycles s := by
  obtain ⟨u,hu,hw,e⟩ := ha
  have id : a = centralLetter (cube_central hu) hw := injective (e.trans (decode_center (cube_central hu) hw).symm)
  rw [id]
  exact (sectionCycle ad (cube_central hu) hw).property

omit [CharZero k] in
theorem Carries.decrease (h : m ≤ n) (ha : Carries n s a) : Carries m s a := by
  obtain ⟨u,hu,hw,e⟩ := ha
  exact ⟨u,Point.decrease _ h hu,hw,e⟩

theorem Carries.mul (ha : Carries m s a) (hc : Carries n t c) :
    Carries (m+n) (s+t+1) ((source ad).mul a c) := by
  obtain ⟨u,hu,hw,e⟩ := ha
  obtain ⟨v,hv,hg,d⟩ := hc
  refine ⟨u*v,Point.product _ hu hv,?_,?_⟩
  · rw [show s+t+1+1=s+1+(t+1) by omega]
    exact degree.mul hw hg
  · change decode k T (product k T a c) = _
    rw [decode_mul,e,d,map_mul]

omit [CharZero k] in
theorem Carries.zero (ha : Carries m s a) (hm : Fintype.card T < m) : a = 0 := by
  obtain ⟨u,hu,hw,e⟩ := ha
  apply injective
  rw [e,Point.end_filtration _ hm hu,map_zero,map_zero]

def generated (m : ℕ) (p : ℤ) : Set (Co k (Index k T)) :=
  {f | ∃ s q : ℤ, s+1+q=p ∧ ∃ a : L k T, Carries m s a ∧
    ∃ z : (source ad).bar.cycles q, ((source ad).mul a).comp (symbol z) = f}

def layer (m : ℕ) (p : ℤ) : Submodule k (Co k (Index k T)) :=
  exacts (source ad) p ⊔ Submodule.span k (generated ad m p)

theorem boundaries_le (m : ℕ) (p : ℤ) : exacts (source ad) p ≤ layer ad m p := le_sup_left

theorem generate (ha : Carries m s a) (z : (source ad).bar.cycles q) :
    ((source ad).mul a).comp (symbol z) ∈ layer ad m (s+1+q) :=
  (show Submodule.span k (generated ad m _) ≤ layer ad m (s+1+q) from le_sup_right)
    (Submodule.subset_span ⟨s,q,rfl,a,ha,z,rfl⟩)

theorem include_zero (z : (source ad).bar.cycles p) : symbol z ∈ layer ad 0 p := by
  have h1 : (1 : End k I) ∈ Point.E (omitted0 k T) 0 :=
    Point.mono_mem _ [] (n:=0) le_rfl
  have wt1 : wt ((-1:ℤ)+1) (1 : End k I) := by
    rw [neg_add_cancel]
    exact exterior_wt (T:=T) []
  have h : Carries 0 (-1) (frame ad).unit.e := by
    refine ⟨1,h1,wt1,?_⟩
    change decode k T ((frame ad).encode 0 (algebra ad).u) = _
    rw [frame_decode,map_one];rfl
  have e : ((source ad).mul (frame ad).unit.e).comp (symbol z) = symbol z :=
    LinearMap.ext fun v => (frame ad).unit.leftUnit _
  have a := generate ad h z
  rwa [e,neg_add_cancel,zero_add] at a

theorem too_far (hm : Fintype.card T < m) (p : ℤ) : layer ad m p ≤ exacts (source ad) p := by
  refine sup_le le_rfl (Submodule.span_le.mpr ?_)
  rintro f ⟨s,q,_,a,ha,z,rfl⟩
  rw [ha.zero hm,map_zero,LinearMap.zero_comp]
  exact Submodule.zero_mem _

#print axioms Carries.strict
#print axioms include_zero
#print axioms too_far
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
