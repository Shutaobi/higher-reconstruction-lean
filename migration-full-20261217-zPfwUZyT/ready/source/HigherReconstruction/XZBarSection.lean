import HigherReconstruction.XZBarLaurent

/-!
# A normalized bar section on all pairs and a nonboundary test

No comparison theorem is required for the existence of the extra class:
every pair gives a cocycle on all Laurent words, and two different pairs
cannot differ by any degree −1 coboundary, even allowing arbitrary
(non-normalized) functionals in the primitive search.
-/
noncomputable section
namespace HigherReconstruction.AbsoluteFixture.Shuffle
open Finsupp XZ PowerSeries
universe u
variable {k : Type u} [Field k]

def Normalized (f : Functional k) : Prop := ∀ w, 0 ∈ w → f (atom w) = 0

theorem ord_normal (c : ℕ → k) : Normalized (ordC c) := by
  intro w hw
  have hn : ¬ ∀ a ∈ w, a%2≠0 := fun h => h 0 hw rfl
  rw [ord_atom,av,if_neg hn]

theorem extra_normal (c : ℕ → k) : Normalized (extraC c) := by
  intro w hw
  rw [extra_atom]
  cases w with
  | nil => rfl
  | cons a w =>
    rcases List.mem_cons.mp hw with ha|he
    · subst a; simp [ev,half]
    · have hz := ord_normal c w he
      rw [ord_atom] at hz
      simp [ev,hz]

theorem outer_sum (t : ℤ) (f g : Functional k) (x : Outer k) :
    applyOuter t (f+g) x = applyOuter t f x + applyOuter t g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => simp only [map_add,hx,hy]; abel
  | single uv c =>
    simp only [applyOuter,linearCombination_single,LinearMap.add_apply,gradedMul]
    split <;> simp [mul_add]
    split <;> simp

theorem apply_zero_outer (t : ℤ) (x : Outer k) : applyOuter t 0 x = 0 := by
  have h := outer_sum t 0 0 x
  rw [add_zero] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem sum_cycle {f g : Functional k} (hf : IsCycle f) (hg : IsCycle g) :
    IsCycle (f+g) := fun w => by rw [outer_sum,hf,hg,add_zero]

theorem read_sum (f g : Functional k) : readBar (f+g) = readBar f + readBar g := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp [readBar]

def seriesBar (a b : PowerSeries k) : Functional k :=
  ordC (fun n => coeff n a) + extraC (fun n => coeff n b)

theorem seriesBar_cycle (a b : PowerSeries k) :
    Normalized (seriesBar a b) ∧ IsCycle (seriesBar a b) ∧ barD 0 (seriesBar a b) = 0 := by
  have h : IsCycle (seriesBar a b) := sum_cycle (ordinary_cycle _) (extra_cycle _)
  refine ⟨?_,h,cycle_barD_zero h⟩
  intro w hw
  rw [seriesBar,LinearMap.add_apply,ord_normal _ w hw,extra_normal _ w hw,add_zero]

@[simp] theorem read_seriesBar (a b : PowerSeries k) : readBar (seriesBar a b) = (a,b) := by
  rw [seriesBar,read_sum,ordinary_read,extra_read]
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp

theorem image_all (g : cochains k 0) :
    ∃ f : Functional k, Normalized f ∧ barD 0 f = 0 ∧ restrict f = g := by
  let a := (readPS g).1
  let b := (readPS g).2
  obtain ⟨hn,_,hd⟩ := seriesBar_cycle a b
  exact ⟨seriesBar a b, hn,hd, by rw [restrict,read_seriesBar]; exact write_read g⟩

theorem distinct_mod_boundaries {a b c d : PowerSeries k} :
    (∃ v, seriesBar a b - seriesBar c d = barD (-1) v) ↔ a=c ∧ b=d := by
  constructor
  · intro h; simpa using boundary_obstruction h
  · rintro ⟨rfl,rfl⟩
    refine ⟨0,?_⟩
    apply LinearMap.ext; intro w
    simp [barD_apply,apply_zero_outer]

theorem read_zero : readBar (0 : Functional k) = 0 := by
  apply Prod.ext <;> apply PowerSeries.ext <;> intro n <;> simp [readBar]

theorem extra_not_boundary (k : Type u) [Field k] :
    ∃ f : Functional k, Normalized f ∧ barD 0 f = 0 ∧ readBar f = (0,1) ∧
      ¬ ∃ v, f = barD (-1) v := by
  obtain ⟨hn,_,hd⟩ := seriesBar_cycle (0 : PowerSeries k) 1
  refine ⟨seriesBar 0 1,hn,hd,read_seriesBar _ _,?_⟩
  rintro ⟨v,hv⟩
  have h := congrArg readBar hv
  rw [read_seriesBar,read_boundary] at h
  exact one_ne_zero (congrArg Prod.snd h)

theorem extra_support (c : ℕ → k) (w : List ℤ) :
    deg w % 2 ≠ 0 ∨ extraC c (atom w) = 0 := by
  rw [extra_atom]
  cases w with
  | nil => right; rfl
  | cons a w =>
    by_cases ha : a%2=0
    · rcases even_or_vanish c w with he|hv
      · left; rw [deg_head]; omega
      · right; simp [ev,hv]
    · right; simp [ev,ha]

theorem extra_pair_zero (c d : ℕ → k) (x : Double k) :
    pairWord (extraC c) (extraC d) x = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | single uv b =>
    rcases uv with ⟨u,v⟩
    rw [show single (u,v) b = b • tensorCell u v by simp [tensorCell,smul_single],
      map_smul,pair_cell]
    rcases extra_support c u with hu|hu <;> rcases extra_support d v with hv|hv <;>
      simp only [gradedMul,hu,hv] <;> split <;> simp_all

/-- Stronger than square-zero in cohomology: these bar cochains compose to zero. -/
theorem extra_cup_zero (c d : ℕ → k) : barCup (extraC c) (extraC d) = 0 := by
  apply LinearMap.ext; intro w
  exact extra_pair_zero c d (diagonal w)

#print axioms seriesBar_cycle
#print axioms image_all
#print axioms distinct_mod_boundaries
#print axioms extra_not_boundary
#print axioms extra_cup_zero
end HigherReconstruction.AbsoluteFixture.Shuffle
