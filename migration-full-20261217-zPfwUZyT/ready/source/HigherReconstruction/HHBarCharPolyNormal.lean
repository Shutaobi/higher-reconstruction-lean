import HigherReconstruction.HHBarCharPolyD

/-!
Reduction in the polynomial family itself, not just at each point
separately: use the uniform nilpotence bound and the linear
coordinate quotient to stay inside polynomial-valued sections.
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

open Polys

namespace Omission
variable (M : Omission T b) (i j : Bool) [CharZero k]
    {S : Finset I} {z : k → ordinary k I} {a : I}


def spreadData (ha : a ∈ T) : Strip.Axis (k → ordinary k I) :=
  Strip.Axis.family (fun u : k => M.data (time i u) (time j u) ha)
    ⟨Fintype.card T/2+1,fun u x => (M.left_iter (time j u) a (Fintype.card T/2+1) x).trans
      (by rw [M.adjust_nil,zero_mul])⟩

omit [CharZero k] in
theorem spread_wipe (a : I) (hz : z ∈ polyGood k S n) :
    (fun t => wipe k a (z t)) ∈ polyGood k S n :=
  ⟨Poly.left hz.1 (eraseK k a),fun t => good_wipe a (hz.2 t)⟩

omit [CharZero k] in
theorem spread_cut (a : I) (hz : z ∈ polyGood k S n) :
    (fun t => cut k a (z t)) ∈ polyGood k S (n+1) :=
  ⟨Poly.left hz.1 (overK (cut k a)),fun t => good_cut a (hz.2 t)⟩

omit [CharZero k] in
theorem spread_rise (hn : a ∉ S) (hz : z ∈ polyGood k S n) :
    (fun t => rise k a * z t) ∈ polyGood k S (n-1) :=
  ⟨Poly.left hz.1 (overK (LinearMap.mulLeft (Target k I) (rise k a))),
    fun t => good_rise hn (hz.2 t)⟩

omit [CharZero k] in
theorem spread_N (h : S ⊆ T) (a : I) (hz : z ∈ polyGood k S n) :
    (fun u => M.adjust (time j u) a * z u) ∈ polyGood k S n :=
  ⟨M.adjust_poly j a hz.1,fun t => M.left_good _ h a (hz.2 t)⟩

omit [CharZero k] in
theorem spread_mono (h : S ⊆ T) (hz : z ∈ polyGood k T n) : z ∈ polyGood k S n :=
  ⟨hz.1,fun t => good_mono h (hz.2 t)⟩

theorem poly_step (h : S ⊆ T) (ha : a ∈ T) (hn : a ∉ S)
    (hz : z ∈ polyGood k S n) (hd : M.polyD i j z ∈ polyGood k (insert a S) (n+1)) :
    ∃ v ∈ polyGood k ∅ (n-1), z - M.polyD i j v ∈ polyGood k (insert a S) n := by
  let L := M.spreadData i j ha
  have hc : L.c (L.d z) = 0 := funext fun t =>
    ((hd.2 t).2 a (Finset.mem_insert_self _ _)).1
  have hf : L.σ (L.d z) = L.d z := funext fun t =>
    ((hd.2 t).2 a (Finset.mem_insert_self _ _)).2
  obtain ⟨v,hv,r,hr,cr,sr,e⟩ := L.strip (polyGood k S n) (polyGood k S (n-1))
    (fun _ hx => M.spread_N j h a hx)
    (fun _ hx => ⟨spread_wipe a hx,funext fun t => wipe_idem a _⟩)
    (fun _ hx => poly_division hn hx)
    (fun _ hx => spread_rise hn hx)
    (fun _ hx => by simpa only [add_sub_cancel_right] using spread_rise hn (spread_cut a hx))
    z hz hc hf
  refine ⟨v,spread_mono (Finset.empty_subset S) hv,?_⟩
  rw [show z - M.polyD i j v = r from e]
  exact ⟨hr.1,fun t => good_insert.mpr ⟨hr.2 t,congrFun cr t,congrFun sr t⟩⟩

theorem poly_normal (hz : z ∈ polyGood k ∅ n) (hd : M.polyD i j z ∈ polyGood k T (n+1)) :
    ∃ v ∈ polyGood k ∅ (n-1), z - M.polyD i j v ∈ polyGood k T n :=
  Strip.reduce (T:=T) (M.polyD i j).toAddMonoidHom (M.polyD_sq i j)
    (fun S => polyGood k S n) (polyGood k ∅ (n-1)) (fun S x => x ∈ polyGood k S (n+1))
    (fun _ h _ hx => spread_mono h hx)
    (fun _ _ ha hn h _ hx => M.poly_step i j h ha hn hx)
    z hz hd

#print axioms poly_normal
end Omission
end Axis
end HigherReconstruction.Characteristic.K
