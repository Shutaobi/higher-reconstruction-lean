import HigherReconstruction.DiagonalAngularFaceOrientationRows
import HigherReconstruction.HHAngularCFTensor
import HigherReconstruction.HHAngularCFPointed
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.ContactFormal.NormalizedBar
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Graded
open HigherReconstruction.ContactFormal.NormalizedBar.Resolution.Small
open HigherReconstruction.BarCoderivation
open HigherReconstruction.Characteristic.Unfold
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.ContactFormal.BarAdjacent
open HigherReconstruction.HHBarMap
open Weight.CellLink (key joint vector)
open scoped Classical
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 145000
universe z
variable {K : Type z} [Field K] {k I : Type} [Field k] [Fintype I] [DecidableEq I]
    [CharZero k] {n : ℕ} (B : Palette k I) (o : Weight.Labels I)

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration

variable {n : ℕ}
namespace Singleton
open Star (down graph)
open scoped Classical
open Finset
variable (c : Fin n → Option I) (a : ℤ) (d : Fin n → ℤ)

abbrev colour : Colour 0 n I := c ∘ down n
abbrev exact : Vertex 0 n → ℤ := Sum.elim (fun _ => a) d

theorem total_slots {V : Type*} [AddCommMonoid V] (f : Slot 0 n → V) :
    (∑ i, f i) = ∑ i : Fin n, f (.inr i) :=
  Fintype.sum_equiv (down n) _ _ (fun i => congrArg f ((down n).symm_apply_apply i).symm)

theorem body_source (j : Fin n) :
    body (graph n) (colour c) (exact a d) (.inr j) (.inl 0) = a := by
  simp [body,graph]

theorem body_before (i j : Fin n) (h : i < j) :
    body (graph n) (colour c) (exact a d) (.inr j) (.inr i) = d i := by
  rw [body,total_slots]
  have e : (∑ t : Fin n,
      if position (.inr j : Slot 0 n) < position (.inr t : Slot 0 n) ∧
          (graph n).dst (.inr t) = .inr i then axisDegree (colour c (.inr t)) else 0) = 0 := by
    apply sum_eq_zero
    intro t _
    by_cases ht : t = i
    · subst t
      simp [position,graph,down,not_lt_of_ge h.le]
    · simp [graph,down,ht]
  rw [e,sub_zero]
  rfl

theorem remains_ground (j i : Fin n) :
    remains (graph n) (colour c) (.inr j) (.inr i) = 0 := by simp [remains]

theorem remains_source (j : Fin n) :
    remains (graph n) (colour c) (.inr j) (.inl 0) =
      Star.Tau.before (Star.Tau.q c) j + Star.Tau.q c j := by
  rw [remains,total_slots,Star.Tau.before]
  have hsum : (∑ i : Fin n, if i = j then Star.Tau.q c j else 0) = Star.Tau.q c j := by simp
  rw [← hsum,← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases e : t = j
  · subst t; simp [position,graph,down,Star.Tau.q,dual]
  · by_cases h : t < j
    · simp [position,graph,down,Star.Tau.q,dual,h,h.le,e]
    · have q : ¬ t ≤ j := fun i => h (lt_of_le_of_ne i e)
      simp [position,graph,down,h,q,e]

theorem one_sum (f : Fin 1 → ℤ) : (∑ i, f i) = f 0 := Fin.sum_univ_one f

theorem before_source (j : Fin n) :
    before (graph n) (colour c) (exact a d) (.inr j) (.inl 0) = 0 := by
  unfold before
  apply sum_eq_zero
  rintro (v|v) _
  · obtain rfl := Subsingleton.elim (α:=Fin 1) v 0
    simp
  · simp [address]

theorem before_ground (j : Fin n) :
    before (graph n) (colour c) (exact a d) (.inr j) (.inr j) =
      a + Star.Tau.before (Star.Tau.q c) j + Star.Tau.q c j + Star.Tau.before d j := by
  rw [before,Fintype.sum_sum_type,one_sum]
  simp only [address,Fin.val_zero,zero_add,lt_of_lt_of_le zero_lt_one
    (Nat.le_add_right 1 j.val),if_pos]
  rw [body_source,remains_source]
  have hsum : (∑ i : Fin n, if 1+i.val < 1+j.val then
      body (graph n) (colour c) (exact a d) (.inr j) (.inr i) +
        remains (graph n) (colour c) (.inr j) (.inr i) else 0) = Star.Tau.before d j := by
    unfold Star.Tau.before
    apply sum_congr rfl
    intro i _
    by_cases h : i < j
    · have e : 1+i.val < 1+j.val := by omega
      simp [e,h,body_before c a d i j h,remains_ground]
    · have e : ¬ 1+i.val < 1+j.val := by omega
      simp [e,h]
  rw [hsum]
  ring

theorem op (one : ∀ i j, c i = none → c j = none → i = j) (j : Fin n) :
    operator (graph n) (colour c) (exact a d) (.inr j) = Star.Tau.operation a c d j := by
  unfold operator Star.Tau.operation
  change axisDegree (c j) - axisDegree (c j) *
    before (graph n) (colour c) (exact a d) (.inr j) (.inr j) - dual (colour c) (.inr j) *
      (before (graph n) (colour c) (exact a d) (.inr j) (.inl 0) +
        body (graph n) (colour c) (exact a d) (.inr j) (.inl 0)) = _
  rw [before_ground, before_source, body_source]
  change axisDegree (c j) - axisDegree (c j) * _ - Star.Tau.q c j * (0+a) = _
  have hz : Star.Tau.q c j * Star.Tau.before (Star.Tau.q c) j = 0 := by
    cases h : c j with
    | some i => simp [Star.Tau.q,h,axisDegree]
    | none =>
      have w : Star.Tau.before (Star.Tau.q c) j = 0 := by
        unfold Star.Tau.before
        apply sum_eq_zero
        intro i _
        by_cases e : i < j
        · cases hi : c i with
          | none => exact (e.ne (one i j hi h)).elim
          | some t => simp [e,Star.Tau.q,hi,axisDegree]
        · simp [e]
      rw [w,mul_zero]
  linear_combination hz

theorem exchange : exchanges 0 n = Star.Tau.formCross n := by
  unfold exchanges Star.Tau.formCross Star.Tau.before
  have h : (∑ t : Slot 0 n, ∑ u : Slot 0 n, if position t < position u then (1:ℤ) else 0) =
      ∑ t : Fin n, ∑ u : Fin n, if t < u then (1:ℤ) else 0 := by
    rw [total_slots]
    apply sum_congr rfl
    intro t _
    rw [total_slots]
    simp only [position,Nat.mul_zero,Nat.zero_add,Fin.lt_def]
  rw [h,Finset.sum_comm]

theorem exact_exponent (one : ∀ i j, c i = none → c j = none → i = j) : exponent (graph n) (colour c) (exact a d) = Star.Tau.original a c d := by
  rw [exponent,Star.Tau.original,total_slots,exchange]
  have h : (∑ e, operator (graph n) (colour c) (exact a d) (.inr e)) =
    ∑ e, Star.Tau.operation a c d e := Finset.sum_congr rfl (fun e _ => op c a d one e)
  rw [h,one_sum,originalDegree,Star.Tau.γ,total_slots]
  simp [exact,graph,colour,down,dual,Star.Tau.q]
  rfl

#print axioms exact_exponent
end Singleton
end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Motion.Stokes.Configuration
end


