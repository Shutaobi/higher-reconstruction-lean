import HigherReconstruction.HHBarCharGaugeEnds

/-! Assemble finite gauges for homogeneous cubics in the central
exterior ideal, including arbitrary finite Laurent coefficients. -/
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


def Built (u : End k I) : Prop :=
  ∃ (a : L k T) (H : Op k (Index k T)), decode k T a = includeC k I u ∧
    Valid (source ad) a H ∧ Advances (T:=T) H ∧
    ∀ p : ℤ, ∃ P, Transfers (source ad) a H p P

theorem zero : Built ad 0 := by
  refine ⟨0,0,by rw [map_zero,map_zero],Valid.zero _,?_,fun p => ⟨0,Transfers.zero _ _⟩⟩
  intro m v _
  exact Submodule.zero_mem _

theorem add {v : End k I} (h : Built ad u) (j : Built ad v) : Built ad (u+v) := by
  obtain ⟨a,F,ha,va,fa,pa⟩ := h
  obtain ⟨d,H,hd,vd,fd,pd⟩ := j
  refine ⟨a+d,F+H,by rw [map_add,map_add,ha,hd],va.add vd,?_,?_⟩
  · intro m w hw
    exact Submodule.add_mem _ (fa m w hw) (fd m w hw)
  · intro p
    obtain ⟨P,hP⟩ := pa p
    obtain ⟨Q,hQ⟩ := pd p
    exact ⟨P+Q,hP.add hQ⟩

theorem atomic {v : End k I} (hu : u ∈ Point.E (omitted0 k T) 1) (gu : wt 1 u)
    (hv : v ∈ Point.E (omitted0 k T) 1) (gv : wt 0 v) : Built ad (u*v) := by
  have gz : wt ((-1:ℤ)+1) v := by rw [neg_add_cancel]; exact gv
  let x := centralLetter (p:=0) (cube_central hu) gu
  let y := centralLetter (p:=-1) (cube_central hv) gz
  have hx : Carries 1 0 x := ⟨u,hu,gu,decode_center (p:=0) (cube_central hu) gu⟩
  have hy : Carries 1 (-1) y := ⟨v,hv,gz,decode_center (p:=-1) (cube_central hv) gz⟩
  refine ⟨(source ad).mul x y,DiagonalBar.Gauge.two (source ad) x y,?_,
    valid_two (hx.strict ad) (hy.strict ad),advances_two ad hx hy,
    fun p => ⟨_,transfers_two (hx.strict ad) (hy.strict ad) p⟩⟩
  change decode k T (product k T x y) = _
  rw [decode_mul,show decode k T x = includeC k I u from decode_center (p:=0) (cube_central hu) gu,
    show decode k T y = includeC k I v from decode_center (p:=-1) (cube_central hv) gz,map_mul]

theorem build (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) : Built ad u := by
  refine part_induction (Built ad) 1 hu gu (zero ad) (fun _ _ a b => add ad a b) ?_
  intro w r s l e
  cases w with
  | nil => simp at l
  | cons i w =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at e
    rw [List.length_cons] at l
    have a := part_wt w r s
    rw [show 2*r+(w.length:ℤ)=0 by omega] at a
    rw [O.part_cons]
    exact atomic ad (Point.mono_single _ i) (contraction_wt i)
      (Point.decrease _ (by omega : 1 ≤ w.length) (O.part_member w r s)) a

theorem obtain_gauge (hu : u ∈ Point.E (omitted0 k T) 3) (gu : wt 1 u) (p : ℤ) :
    ∃ (H : Op k (Index k T)) (P : Module.End k (Co k (Index k T))),
      Valid (source ad) (twistOdd ad hu gu).x H ∧
      Transfers (source ad) (twistOdd ad hu gu).x H p P ∧
      Valid.term (frame ad).unit H (2*Fintype.card T+1) = 0 := by
  obtain ⟨w,H,e,h,j,a⟩ := build ad hu gu
  obtain ⟨P,hP⟩ := a p
  have he : w = (twistOdd ad hu gu).x :=
    injective (e.trans (twistMatrix ad hu gu).symm)
  rw [he] at h hP
  exact ⟨H,P,h,hP,stop (by omega : 2*Fintype.card T < 2*Fintype.card T+1)
    _ (orbit ad j _)⟩

#print axioms build
#print axioms obtain_gauge
end Ends
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
