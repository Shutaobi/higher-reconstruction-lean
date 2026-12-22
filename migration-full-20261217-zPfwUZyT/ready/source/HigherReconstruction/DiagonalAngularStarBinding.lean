import HigherReconstruction.DiagonalAngularStarShape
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

/- The period label is ordinary differentiation. The Laurent factor turning
   it into an Euler derivative belongs to the aerial coefficient. -/
def arrow : Option I → Label I
  | some i => .exterior i
  | none => .ordinary

def sizes (v : Vertex 0 n → B.S) : Fin n → ℤ := fun i => B.g (v (.inr i)) + 1

def decoration (c : Fin n → Option I) (a : ℤ) : Decorated B 0 n where
  toGraph := graph n
  label e := arrow (c (down n e))
  incomingOrder := inputs n
  distinct := distinct
  incidence := incidence
  order := vertexOrder n
  unique := unique n
  complete := complete n
  prefactor v := Weight.χ k a * koszulSign k
    (CF.coord c + tensorCross c (sizes B v) + suspend (sizes B v))

omit [Fintype I] in
theorem arrow_at (c : Option I) (i : I) :
    (arrow c).exps i = if c = some i then 1 else 0 := by
  cases c <;> simp [arrow,Label.exps,Finsupp.single_apply]

omit [Fintype I] [DecidableEq I] in
theorem arrow_period (c : Option I) :
    (arrow c).periods = periodFlag c := by cases c <;> rfl

theorem exponents (m : Cell I n) (σ : Equiv.Perm (Fin n)) :
    (∑ e : Slot 0 n, (arrow ((m.word ∘ σ) (down n e))).exps) = Weight.CellLink.idx m := by
  rw [Fintype.sum_equiv ((down n).trans σ)
    (fun e => (arrow ((m.word ∘ σ) (down n e))).exps) (fun i => (arrow (m.word i)).exps)
    (fun _ => rfl)]
  ext i
  rw [Finsupp.finset_sum_apply,Weight.CellLink.idx_apply,← m.card (some i),countColor]
  simp only [arrow_at,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem periods_at (m : Cell I n) (σ : Equiv.Perm (Fin n)) :
    (∑ e : Slot 0 n, (arrow ((m.word ∘ σ) (down n e))).periods) = (m.count none:ℤ) := by
  rw [Fintype.sum_equiv ((down n).trans σ)
    (fun e => (arrow ((m.word ∘ σ) (down n e))).periods) (fun i => (arrow (m.word i)).periods)
    (fun _ => rfl)]
  simp only [arrow_period]
  exact upper_cell m

omit [CharZero k] in
theorem binding (m : Cell I n) (σ : Equiv.Perm (Fin n)) (a : ℤ) (b : ℤ × Finset I) :
    Binding (fun _ : Fin 1 => key m b) (decoration B (m.word ∘ σ) a) := by
  have h (i : Fin 1) :
      Finset.univ.filter (fun e => (decoration B (m.word ∘ σ) a).src e = i) =
        Finset.univ := Finset.filter_true_of_mem fun _ _ => Subsingleton.elim (α:= Fin 1) _ _
  constructor
  · intro e
    change arrow _ ≠ .logarithmic
    cases (m.word ∘ σ) (down n e) <;> simp [arrow]
  · intro i
    rw [h]
    exact exponents m σ
  · intro i
    rw [h]
    exact (periods_at m σ).trans (Weight.CellLink.tag_eta _ b.2 m.once).symm

#print axioms decoration
#print axioms exponents
#print axioms periods_at
#print axioms binding

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

