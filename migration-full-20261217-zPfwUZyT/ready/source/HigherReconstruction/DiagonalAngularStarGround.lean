import HigherReconstruction.DiagonalAngularStarRead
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
variable {P : Palette k I} {j : Weight.Key I}

def colourings (j : Weight.Key I) (n : ℕ) : Finset (Fin n → Option I) :=
  Finset.univ.filter fun c =>
    (∀ i, countColor c (some i) = j.e i) ∧ (countColor c none : ℤ) = Weight.eta j.s

omit [CharZero k] in
theorem binds {c : Fin n → Option I} (h : c ∈ colourings j n) (a : ℤ) :
    Binding (fun _ : Fin 1 => j) (decoration B c a) := by
  obtain ⟨he,hu⟩ := (Finset.mem_filter.mp h).2
  constructor
  · intro e
    change arrow _ ≠ .logarithmic
    cases c (down n e) <;> simp [arrow]
  · intro i
    obtain rfl := Subsingleton.elim (α:=Fin 1) i 0
    rw [outgoing,Fintype.sum_equiv (down n)
      (fun e => ((decoration B c a).label e).exps)
      (fun i => (arrow (c i)).exps) (fun _ => rfl)]
    ext t
    change _ = j.e t
    rw [Finsupp.finset_sum_apply,← he t,countColor]
    simp only [arrow_at,← Finset.sum_filter,Finset.sum_const,smul_eq_mul,mul_one]
  · intro i
    obtain rfl := Subsingleton.elim (α:=Fin 1) i 0
    rw [outgoing,Fintype.sum_equiv (down n)
      (fun e => ((decoration B c a).label e).periods)
      (fun i => (arrow (c i)).periods) (fun _ => rfl)]
    have a' (i : Fin n) : (arrow (c i)).periods =
        if c i = none then (1:ℤ) else 0 := by cases c i <;> rfl
    rw [← hu,countColor]
    simp only [a',← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

def paint (j : Weight.Key I) (n : ℕ) : (Fin n → Option I) ↪ Decorated B 0 n :=
  ⟨fun c => decoration B c (Cut.reorderEuler o j),decorator_injective B _⟩

theorem exact_colours (j : Weight.Key I) (n : ℕ) :
    distinctStars B o j n = (colourings j n).map (paint B o j n) := by
  ext G
  rw [distinctStars,List.mem_toFinset,Finset.mem_map]
  constructor
  · intro hg
    have b : Binding (fun _ : Fin 1 => j) G := bound B o (fun _ => j) G hg
    exact ⟨Tau.flags B G, Finset.mem_filter.mpr ⟨Finset.mem_univ _,letters_count b,
      eulers_count b⟩, (raw_fixed o (j:=j) hg).symm⟩
  · rintro ⟨c,h,rfl⟩
    have m := canonical_present o (binds B h (Cut.reorderEuler o j))
    rw [canonical,Tau.read_flags] at m
    exact m

variable [LinearOrder K] (C : Motion.Charts K P)

/-- No graph data remain on the right: the colours are the assignments
with exactly the chosen odd multiplicities and the one possible Euler
edge. The mean is over distinct assignments, not repeated flags. -/
theorem ground (j : Weight.Key I) (w : Fin n → E P) :
    C.map [j] (List.ofFn w) =
      P.basic.repr (((colourings j n).card:k)⁻¹ •
        ∑ c ∈ colourings j n, (Weight.χ k (Cut.reorderEuler C.labels j) *
          koszulSign k (Tau.original (aero j).1 c
            (fun i => Taylor.internal P false (w i)))) •
          (aerialInput C.labels k j * hitProduct P c w)) := by
  rw [chart_formula,exact_colours,Finset.card_map,Finset.sum_map]
  congr 2
  apply Finset.sum_congr rfl
  intro c _
  change orientedScalar C.labels j (decoration P c (Cut.reorderEuler C.labels j)) w •
    Laurent.wedge P (decoration P c (Cut.reorderEuler C.labels j)).flags
      (decoration P c (Cut.reorderEuler C.labels j)).order _ = _
  rw [wedge_at,orientedScalar,Tau.read_flags]

include B o in
theorem scalar_count (j : Weight.Key I) (h : Weight.arity j.s j.e.degree = (n:ℤ)) :
    ((colourings j n).card:k)⁻¹ = (multiplicity j:k) * (n.factorial:k)⁻¹ := by
  have e := cancel B o j h
  rw [exact_colours,Finset.card_map] at e
  exact e.symm

theorem ground_multinomial (j : Weight.Key I) (w : Fin n → E P) :
    C.map [j] (List.ofFn w) =
      P.basic.repr (((multiplicity j:k) * (n.factorial:k)⁻¹) •
        ∑ c ∈ colourings j n, (Weight.χ k (Cut.reorderEuler C.labels j) *
          koszulSign k (Tau.original (aero j).1 c
            (fun i => Taylor.internal P false (w i)))) •
          (aerialInput C.labels k j * hitProduct P c w)) := by
  rw [ground]
  by_cases hj : Weight.arity j.s j.e.degree = (n:ℤ)
  · rw [scalar_count P C.labels j hj]
  · have he : colourings j n = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro c hc
      exact hj (length (j:=j) (binds P hc 0))
    rw [he,Finset.sum_empty,smul_zero,smul_zero]

#print axioms ground_multinomial
#print axioms scalar_count
#print axioms binds
#print axioms exact_colours
#print axioms ground
end Occurrence

end HigherReconstruction.ContactFormal.HKR.CF.Laurent.Angle.Star
end

