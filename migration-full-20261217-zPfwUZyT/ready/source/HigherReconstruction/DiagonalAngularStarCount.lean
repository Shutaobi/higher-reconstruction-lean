import HigherReconstruction.DiagonalAngularStarLiteral
import HigherReconstruction.DiagonalAngularSlotOrientation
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

namespace Occurrence
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
variable {P : Palette k I} {j : Weight.Key I} {G : Decorated P 0 n}

omit [CharZero k] in
theorem colours (h : Binding (fun _ => j) G) (e : Slot 0 n) :
    G.label e = arrow (Tau.flags P G (down n e)) := by
  rcases e with ⟨i,_⟩|i
  · exact Fin.elim0 i
  change G.label (.inr i) = arrow (Tau.fromLabel (G.label (.inr i)))
  have u := h.honest (.inr i)
  cases t : G.label (.inr i) with
  | exterior i => rfl
  | ordinary => rfl
  | logarithmic => exact (u t).elim

omit [CharZero k] in
theorem outgoing (G : Decorated P 0 n) :
    Finset.univ.filter (fun e => G.src e = 0) = Finset.univ :=
  Finset.filter_true_of_mem fun _ _ => Subsingleton.elim (α:=Fin 1) _ _

theorem length (h : Binding (fun _ => j) G) :
    Weight.arity j.s j.e.degree = (n:ℤ) := by
  have a := h.valence 0
  rw [Graph.valence,outgoing,Finset.card_univ,Fintype.card_congr (down n),Fintype.card_fin] at a
  exact a.symm

omit [CharZero k] in
theorem sum_read (h : Binding (fun _ => j) G) {V : Type*} [AddCommMonoid V]
    (f : Label I → V) :
    (∑ e ∈ Finset.univ.filter (fun e => G.src e = 0), f (G.label e)) =
      ∑ i, f (arrow (Tau.flags P G i)) := by
  rw [outgoing]
  exact Fintype.sum_equiv (down n) _ _ (fun e => congrArg f (colours h e))

omit [CharZero k] in
theorem letters_count (h : Binding (fun _ => j) G) (i : I) :
    countColor (Tau.flags P G) (some i) = j.e i := by
  have e := h.exps 0
  rw [sum_read h Label.exps] at e
  have a := congrArg (fun m => m i) e.symm
  change j.e i = (∑ t, (arrow (Tau.flags P G t)).exps) i at a
  rw [Finsupp.finset_sum_apply] at a
  rw [a,countColor]
  simp only [arrow_at,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]

omit [CharZero k] in
theorem eulers_count (h : Binding (fun _ => j) G) :
    (countColor (Tau.flags P G) none:ℤ) = Weight.eta j.s := by
  have e := h.eta 0
  rw [sum_read h Label.periods] at e
  have a (i : Fin n) : (arrow (Tau.flags P G i)).periods =
      if Tau.flags P G i = none then (1:ℤ) else 0 := by
    cases Tau.flags P G i <;> rfl
  rw [← e,countColor]
  simp only [a,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

omit [CharZero k] in
theorem occurrence_count {m : Cell I n} {b : ℤ × Finset I}
    (h : Binding (fun _ => key m b) G) : countColor (Tau.flags P G) = m.count := by
  funext c
  cases c with
  | none => exact_mod_cast (eulers_count h).trans (Weight.CellLink.tag_eta _ b.2 m.once)
  | some i => exact (letters_count h i).trans (Weight.CellLink.idx_apply m i)

def multiplicity (j : Weight.Key I) := ∏ i, (j.e i).factorial

omit [CharZero k] in
theorem factorials (h : Binding (fun _ => j) G) :
    (∏ c, (countColor (Tau.flags P G) c).factorial) = multiplicity j := by
  have a := eulers_count h
  have b : (countColor (Tau.flags P G) none).factorial = 1 := by
    unfold Weight.eta at a
    split at a
    · rw [show countColor (Tau.flags P G) none = 1 by omega,Nat.factorial_one]
    rw [show countColor (Tau.flags P G) none = 0 by omega,Nat.factorial_zero]
  rw [Fintype.prod_option,b,one_mul]
  simp only [multiplicity,letters_count h]

#print axioms colours
#print axioms length
#print axioms letters_count
#print axioms eulers_count
#print axioms occurrence_count
#print axioms factorials
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

