import HigherReconstruction.HHAngularGraphPacket
noncomputable section
namespace HigherReconstruction.ContactFormal.HKR.CF.Laurent
open HigherReconstruction.Characteristic.K.HExt
open HigherReconstruction.Characteristic.K.HExt.Unary
open HigherReconstruction.Characteristic.K.HExt.Unary.Monomial
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge
open scoped Classical
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 125000
set_option linter.unusedSectionVars false
universe z
variable {K : Type z} {k I : Type} [Field K] [Field k] [CharZero k] [Fintype I] [DecidableEq I]
  {b m : ℕ}
namespace Angle
open HigherReconstruction.OddRoof HigherReconstruction.OddRoof.Taylor.Prism
open HigherReconstruction.OddRoof.Taylor.Prism.LaurentRoof.Edge.Geometry
open HigherReconstruction.OddRoof.DiscChart
open HigherReconstruction.FormalDiagonalHessian
open HigherReconstruction.ContactFormal.OddLaurent
open HigherReconstruction.HHBarMap
open HigherReconstruction.Characteristic.Unfold

/-! Admissible monomial decorations. Valence and degree are derived
from the full derivative multi-index and the single possible Euler
flag at each aerial vertex, not imposed separately on the output. -/

def Label.exps : Label I → (I →₀ ℕ)
  | .exterior i => Finsupp.single i 1
  | _ => 0

def Label.periods : Label I → ℤ
  | .ordinary => 1
  | _ => 0

variable {P : Palette k I} {js : Fin (b+1) → Weight.Key I}
structure Binding (js : Fin (b+1) → Weight.Key I) (G : Decorated P b m) : Prop where
  honest : ∀ e, G.label e ≠ .logarithmic
  exps : ∀ i, (∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    (G.label e).exps) = (js i).e
  eta : ∀ i, (∑ e ∈ Finset.univ.filter (fun e => G.src e = i),
    (G.label e).periods) = Weight.eta (js i).s

def aero (j : Weight.Key I) : Pair :=
  (2 * (j.r + Weight.eta j.s) + Weight.theta j.s,Weight.theta j.s)

def change (j : Weight.Key I) : Pair := (intChange j,extChange j)

namespace Binding
variable {G : Decorated P b m} (a : Binding js G)

theorem count (s : Finset (Slot b m)) (h : ∀ e, G.label e ≠ .logarithmic) :
    (s.card:ℤ) = ((∑ e ∈ s,(G.label e).exps).degree:ℤ) + ∑ e ∈ s,(G.label e).periods := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s ne ih =>
    rw [Finset.card_insert_of_notMem ne,Nat.cast_succ,Finset.sum_insert ne,
      Finset.sum_insert ne,Finsupp.degree_add,Nat.cast_add,ih]
    have h' := h e
    cases l : G.label e with
    | exterior i => simp only [Label.exps,Finsupp.degree_single,Label.periods,Nat.cast_one];omega
    | ordinary => simp [Label.exps,Label.periods];omega
    | logarithmic => exact (h' l).elim

theorem effect (s : Finset (Slot b m)) (h : ∀ e, G.label e ≠ .logarithmic) :
    (∑ e ∈ s,(G.label e).shift) =
      (-((∑ e ∈ s,(G.label e).exps).degree:ℤ) - 2*(∑ e ∈ s,(G.label e).periods),
       -((∑ e ∈ s,(G.label e).exps).degree:ℤ)) := by
  induction s using Finset.induction_on with
  | empty => simp; rfl
  | @insert e s ne ih =>
    rw [Finset.sum_insert ne,Finset.sum_insert ne,Finset.sum_insert ne,
      Finsupp.degree_add,Nat.cast_add,ih]
    have h' := h e
    cases l : G.label e with
    | exterior i =>
      ext <;> simp [Label.exps,Label.periods,Label.shift] <;> omega
    | ordinary =>
      ext <;> simp [Label.exps,Label.periods,Label.shift];omega
    | logarithmic => exact (h' l).elim

include a

theorem valence (i : Fin (b+1)) :
    (G.valence i:ℤ) = order (js i) := by
  rw [Graph.valence,count _ a.honest,a.exps,a.eta]
  rfl

theorem summand (i : Fin (b+1)) :
    aero (js i) + (∑ e ∈ Finset.univ.filter (fun e => G.src e = i),(G.label e).shift)
    = change (js i) := by
  rw [effect _ a.honest,a.exps,a.eta]
  ext <;> simp only [aero,change,Prod.fst_add,Prod.snd_add,intChange,extChange,
    Geometry.order,Weight.deg,Weight.theta,Weight.exteriorChange,Weight.arity] <;> omega

theorem order_sum : (∑ i, order (js i)) = (m:ℤ) + 2*(b+1)-2 := by
  simp only [← a.valence]
  have H := G.toGraph.arity
  omega

theorem bidegree (d : Fin m → Pair) :
    (∑ t : Vertex b m, Sum.elim (aero ∘ js) d t) +
      (∑ i : Fin (b+1), ∑ e ∈ Finset.univ.filter (fun e => G.src e = i),(G.label e).shift) =
    (∑ j,d j) + ∑ i, change (js i) := by
  rw [Fintype.sum_sum_type,add_comm _ (∑ j, Sum.elim (aero ∘ js) d (.inr j)),
    add_assoc,← Finset.sum_add_distrib]
  exact congrArg ((∑ j, d j) + ·) (Finset.sum_congr rfl (fun i _ => a.summand i))

end Binding

#print axioms Binding.valence
#print axioms Binding.summand
#print axioms Binding.order_sum
#print axioms Binding.bidegree

end Angle
end HigherReconstruction.ContactFormal.HKR.CF.Laurent
end
