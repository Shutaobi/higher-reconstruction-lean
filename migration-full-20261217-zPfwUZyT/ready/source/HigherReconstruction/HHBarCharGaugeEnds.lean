import HigherReconstruction.HHBarCharGaugeTransfer
import HigherReconstruction.HHBarCharGaugeIterate
import HigherReconstruction.HHBarCharActualNil

/-! Filtration by TOTAL exterior degree of the two outer coefficients.
This is a strict finite bound on actual bar chains. -/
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
namespace Ends
open DiagonalBar.Gauge
variable {u : End k I} {d e : L k T}


def ends (k : Type*) [Field k] (T : Finset I) (m : ℕ) : Submodule k (DiagonalBar.V k (Index k T)) :=
  Submodule.span k {v | ∃ i j : ℕ, m ≤ i+j ∧ ∃ p q : ℤ,
    ∃ a b : L k T, Carries i p a ∧ Carries j q b ∧
    ∃ w, BarTriangular.letter a * w * BarTriangular.letter b = v}

omit [CharZero k] in
theorem mem {i j : ℕ} (h : m ≤ i+j) (ha : Carries i s a) (hc : Carries j t c)
    (w : DiagonalBar.V k (Index k T)) : BarTriangular.letter a*w*BarTriangular.letter c ∈ ends k T m :=
  Submodule.subset_span ⟨i,j,h,s,t,a,c,ha,hc,w,rfl⟩

omit [CharZero k] in
theorem stop (hm : 2*Fintype.card T < m) (v : DiagonalBar.V k (Index k T)) (h : v ∈ ends k T m) : v = 0 := by
  have e : ends k T m ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,l,p,q,a,b,ha,hb,w,rfl⟩
    rw [SetLike.mem_coe,Submodule.mem_bot]
    by_cases he : Fintype.card T < i
    · rw [ha.zero he,map_zero,zero_mul,zero_mul]
    · rw [hb.zero (by omega),map_zero,mul_zero]
  simpa only [Submodule.mem_bot] using e h

def Advances (H : Op k (Index k T)) : Prop :=
  ∀ m, ∀ v ∈ ends k T m, H v ∈ ends k T (m+1)

theorem advances_two (ha : Carries 1 0 a) (hc : Carries 1 (-1) c) :
    Advances (T:=T) (DiagonalBar.Gauge.two (source ad) a c) := by
  intro m
  change ends k T m ≤ (ends k T (m+1)).comap (DiagonalBar.Gauge.two (source ad) a c)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,j,l,p,q,d,e,hd,he,w,rfl⟩
  rw [SetLike.mem_coe,Submodule.mem_comap,two_apply,odd_cell,even_cell,
    DiagonalBar.right_apply,mul_assoc (BarTriangular.letter (DiagonalBar.θ g 1 d)),
    DiagonalBar.left_apply,←mul_assoc (BarTriangular.letter ((source ad).mul a _))]
  apply Submodule.sub_mem
  · exact mem (by omega : m+1 ≤ i+(j+1)) hd (he.mul ad hc) _
  · have h := ((DG.strict_iff (source ad).presentation _ _).mp (hd.strict ad)).1
    rw [DiagonalBar.theta_grade 1 h,map_smul,map_smul,smul_mul_assoc,smul_mul_assoc]
    exact Submodule.smul_mem _ _ (mem (by omega : m+1 ≤ (1+i)+j) (ha.mul ad hd) he _)

theorem unit_carries : Carries 0 (-1) (frame ad).unit.e := by
  have h1 : (1 : End k I) ∈ Point.E (omitted0 k T) 0 :=
    Point.mono_mem _ [] (n:=0) le_rfl
  have hw : wt ((-1:ℤ)+1) (1 : End k I) := by
    rw [neg_add_cancel]
    exact exterior_wt (T:=T) []
  refine ⟨1,h1,hw,?_⟩
  change decode k T ((frame ad).encode 0 (algebra ad).u) = _
  rw [frame_decode,map_one];rfl

theorem orbit {H : Op k (Index k T)} (h : Advances (T:=T) H) (n : ℕ) :
    Valid.term (frame ad).unit H n ∈ ends k T n := by
  induction n with
  | zero =>
    rw [Valid.zero_term,DiagonalBar.StrictUnit.section_apply,DiagonalBar.StrictUnit.theta,
      ←mul_one (BarTriangular.letter (frame ad).unit.e)]
    simpa only [mul_one] using mem (by decide : 0 ≤ 0+0) (unit_carries ad) (unit_carries ad) 1
  | succ n ih => rw [Valid.succ_term]; exact h n _ ih

#print axioms advances_two
#print axioms orbit
end Ends
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
