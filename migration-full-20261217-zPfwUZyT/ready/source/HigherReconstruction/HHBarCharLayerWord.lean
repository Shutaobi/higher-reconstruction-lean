import HigherReconstruction.HHBarCharLayerShift

/-! A monomial of exterior length N contributes N−1 factors to
the Hochschild bracket, with no cup assumption on its strict representative. -/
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

namespace O
open DiagonalBar.Ordered (insert_symbol insert_exact insert_add insert_zero)
local notation "ins" => DiagonalBar.Ordered.insert
variable {u : End k I}


def Reached (z : (source ad).bar.cycles p) (m : ℕ) (s : ℤ) (u : End k I) : Prop :=
  ∃ a : L k T, decode k T a = includeC k I u ∧
    ins g s a (symbol z) ∈ layer ad m (p+s)

omit [CharZero k] [Fintype I] in
omit [DecidableEq I] in
theorem part_member (w : List T) (q : ℤ) (c : k) :
    part w q c ∈ Point.E (omitted0 k T) w.length :=
  Submodule.smul_mem _ _ (Point.mono_mem _ _ le_rfl)

omit [CharZero k] [Fintype I] in
omit [DecidableEq I] in
theorem part_cons (i : T) (w : List T) (q : ℤ) (c : k) :
    part (i::w) q c = contract (omitted0 k T i) * part w q c := by
  rw [part,part,Point.mono_cons,mul_smul_comm]

theorem word_reached (z : (source ad).bar.cycles p) (w : List T) (q : ℤ) (c : k)
    (d : 2*q+(w.length:ℤ) = s+1) :
    Reached ad z (w.length-1) s (part w q c) := by
  induction w generalizing s with
  | nil =>
    have hw := part_wt ([] : List T) q c
    rw [d] at hw
    have hc := part_central ([] : List T) q c
    let a := centralLetter hc hw
    refine ⟨a,decode_center hc hw,?_⟩
    have ha : Carries 0 s a := ⟨part ([] : List T) q c,part_member ([] : List T) q c,hw,decode_center hc hw⟩
    rw [insert_symbol z (ha.strict ad)]
    exact include_zero ad _
  | cons i w ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one] at d
    obtain ⟨b,db,hb⟩ := ih (s:=s-1) (by omega)
    have hw := part_wt w q c
    rw [show 2*q+(w.length:ℤ)=(s-1)+1 by omega] at hw
    have hc : Carries w.length (s-1) b := ⟨part w q c,part_member w q c,hw,db⟩
    have hd : wt ((0:ℤ)+1) (contract (omitted0 k T i)) := contraction_wt _
    have hx := Point.mono_single (omitted0 k T) i
    let a : L k T := centralLetter (cube_central hx) hd
    have ha : Carries 1 0 a := ⟨_,hx,hd,decode_center (cube_central hx) hd⟩
    refine ⟨(source ad).mul a b,?_,?_⟩
    · change decode k T (product k T a b) = _
      rw [decode_mul,show decode k T a = includeC k I (contract (omitted0 k T i)) from decode_center (cube_central hx) hd,db,
        part_cons,map_mul]
    · have h := step ad z ha hc hb
      rw [sub_add_cancel] at h
      rw [List.length_cons,Nat.add_sub_cancel]; exact h

theorem reached (z : (source ad).bar.cycles p) (hu : u ∈ Point.E (omitted0 k T) m)
    (hw : wt (s+1) u) : Reached ad z (m-1) s u := by
  refine part_induction (Reached ad z (m-1) s) (s+1) hu hw ?_ ?_ ?_
  · exact ⟨0,by rw [map_zero,map_zero],by rw [insert_zero]; exact Submodule.zero_mem _⟩
  · rintro u v ⟨a,ha,fa⟩ ⟨b,hb,fb⟩
    exact ⟨a+b,by rw [map_add,map_add,ha,hb],by
      rw [insert_add]; exact Submodule.add_mem _ fa fb⟩
  · intro w q c l e
    obtain ⟨a,da,h⟩ := word_reached ad z w q c e
    exact ⟨a,da,weaken ad (Nat.sub_le_sub_right l 1) h⟩

theorem insert_reaches (z : (source ad).bar.cycles p) (ha : Carries m s a) :
    ins g s a (symbol z) ∈ layer ad (m-1) (p+s) := by
  obtain ⟨u,hu,hw,d⟩ := ha
  obtain ⟨b,hb,fb⟩ := reached ad z hu hw
  rwa [show a=b from injective (d.trans hb.symm)]

end O
#print axioms O.word_reached
#print axioms O.insert_reaches
end MatrixBar
end Axis
end HigherReconstruction.Characteristic.K
