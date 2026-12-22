import HigherReconstruction.OddRoofAnyLog
/-! §3.1, direct even case. Same field and arbitrary palette dimensions.
An unadjusted strict Taylor comparison suffices. There is no odd extension
or appeal to the external DR theorem in this branch. -/
noncomputable section
namespace HigherReconstruction.OddRoof
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Clifford
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarDesuspension HigherReconstruction.HHBarMap
variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]
set_option maxHeartbeats 800000

namespace Taylor
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.Characteristic.DiagonalBar
namespace Prism
open Characteristic
open Twist (Fn boundary)
open scoped TensorProduct
namespace LinearRoof
variable {J : Type*} [Fintype J] [DecidableEq J] [CharZero k]

variable (P : Palette k I) (R : Palette k J)
  (N : Graph.Network P) (Y : Graph.Network R)
  {F : List (E P) → Letters k (E R)} {M : ℤ}
  (a : Unary.Taylor.Input P.evenFrame R.evenFrame F (operations P N false) (operations R Y false))
  (strict : HigherReconstruction.HHBarMap.Strict (P.u,0) (R.u,0) F)

theorem even_transfer_mu (L : Unary.Strict (evenWeights k I) (evenWeights k J)) :
    Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (mu₀ R) = mu₀ P := by
  have ht : Unary.Taylor.Minimal R.evenFrame (mu₀ R) := ⟨fun _ => rfl,fun _ _ => rfl⟩
  have h := Unary.Taylor.transferred P.evenFrame R.evenFrame L ht
  funext w
  match w with
  | [i,j] => exact h.pair i j
  | [] | [_] | _::_::_::_ => exact transfer_concentrated _ _ (even_binary R) _ (by simp)

include strict in
theorem even_gauge (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    let L := a.even.toStrict
    let G := Unary.Taylor.adjusted P.evenFrame R.evenFrame F L
    let V := Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (evenPoint R Y)
    ∃ X, AnyOrbit.LogWitness P .even M G X ∧
      MC P .even M V ∧
      MCInterval P .even M (evenPoint P N) V
        (Gauge.correction (dg₀ P) X (operations P N false)) (Gauge.dt X) := by
  let L := a.even.toStrict
  let G := Unary.Taylor.adjusted P.evenFrame R.evenFrame F L
  let V := Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (operations R Y false)
  obtain ⟨_,_,_,_,i,_,_,v,_⟩ := a.even_bar
  have g : HigherReconstruction.HHBarMap.Strict (P.u,0) (P.u,0) G :=
    Unary.Taylor.adjusted_unit P.evenFrame R.evenFrame F L strict
  obtain ⟨X,hX⟩ := AnyOrbit.construct P (j:=.even) (by decide) i.graded g v large
  have hv : V [] = 0 := by
    unfold V Unary.Taylor.transfer
    rw [show diagonal (Unary.Taylor.linear P.evenFrame R.evenFrame L).toLinearMap
      (word []) = word [] from map_one _,taylor_word,map_zero]
  have hm : MC P .even M (operations P N false-(raw P .even).m) := by
    rw [raw,dg₀_m]
    exact (even_MC_iff P N large).mpr (N.grade.square false s)
  have h := AnyOrbit.gauge_edge P hX (uncurved_graph P N false) hv i.chain hm
  refine ⟨X,hX,?_⟩
  rw [raw,dg₀_m] at h
  rw [show evenPoint R Y = operations R Y false - mu₀ R from rfl,transfer_sub,even_transfer_mu]
  exact h

include strict in
theorem even_component (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    Joined P .even M (evenPoint P N)
      (Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame a.even.toStrict)
        (evenPoint R Y)) := by
  have h := (even_MC_iff P N large).mpr (N.grade.square false s)
  obtain ⟨_,_,m,g⟩ := even_gauge P R N Y a strict large s
  exact ⟨h,m,.rel _ _ ⟨h,m,_,_,g⟩⟩

include strict in
theorem even_comparison (large : 3*((Fintype.card I:ℤ)+1) < M) (s : ParitySquare P N) :
    let L := a.even.toStrict
    let target := Unary.Taylor.transfer (Unary.Taylor.linear P.evenFrame R.evenFrame L) (evenPoint R Y)
    L.e.symm (Unary.U k J) = ((evenScalar L)⁻¹).val • Unary.U k I ∧
      (∀ v, L.e.symm (sectionOne v) = sectionOne ((evenGL L).symm v)) ∧
      Joined P .even M (evenPoint P N) target := by
  exact ⟨(even_formula a.even.toStrict).2.2.2,(even_formula a.even.toStrict).2.1,
    even_component P R N Y a strict large s⟩

#print axioms even_transfer_mu
#print axioms even_gauge
#print axioms even_component
#print axioms even_comparison
end LinearRoof
end Prism
end Taylor
end HigherReconstruction.OddRoof
