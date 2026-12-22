import HigherReconstruction.GZPresentation
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedFiltration CompletedQuotient CompletedGinzburg PCTensor
open CompletedPathProduct (wordDegree)
open scoped Classical TensorProduct
universe u
variable (k I J : Type u) [Field k] (q : GradedQuiver I J)

abbrev Test := q.Path →₀ k

def degree (p : q.Path) : ℤ := -(wordDegree q p.arrows : ℤ)

def test (p : q.Path) : Test k I J q := Finsupp.single p 1

def inDegree (n : ℤ) : Submodule k (Test k I J q) :=
  Finsupp.supported k k {p | degree I J q p = n}

def pick (n : ℤ) : Module.End k (Test k I J q) :=
  Finsupp.linearCombination k fun p => if degree I J q p = n then test k I J q p else 0

theorem pick_test (n : ℤ) (p : q.Path) :
    pick k I J q n (test k I J q p) = if degree I J q p = n then test k I J q p else 0 := by
  simp [pick,test,Finsupp.linearCombination_single]

theorem test_grade (p : q.Path) : test k I J q p ∈ inDegree k I J q (degree I J q p) :=
  Finsupp.single_mem_supported k _ rfl

theorem covered : (⨆ n, inDegree k I J q n) = ⊤ := by
  apply top_unique
  intro x _
  rw [← Finsupp.sum_single x]
  refine Submodule.sum_mem _ fun p _ => ?_
  have hx := Submodule.smul_mem _ (x p) (test_grade k I J q p)
  have hy : Finsupp.single p (x p) = x p • test k I J q p := by simp [test,Finsupp.smul_single]
  rw [hy]
  exact (le_iSup (inDegree k I J q) _) hx

theorem pick_grade (n : ℤ) (x : Test k I J q) :
    pick k I J q n x ∈ inDegree k I J q n := by
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun p _ => ?_
  have hh : Finsupp.single p (x p) = x p • test k I J q p := by simp [test,Finsupp.smul_single]
  rw [hh,map_smul,pick_test]
  split
  · exact Submodule.smul_mem _ _ (by simpa only [← ‹degree I J q p = n›] using test_grade k I J q p)
  · rw [smul_zero]; exact Submodule.zero_mem _

theorem pick_piece {m : ℤ} {x : Test k I J q} (h : x ∈ inDegree k I J q m) (n : ℤ) :
    pick k I J q n x = if m = n then x else 0 := by
  have hh (p : q.Path) : Finsupp.single p (x p) = x p • test k I J q p := by
    simp [test,Finsupp.smul_single]
  have hx : ∀ p ∈ x.support, degree I J q p = m := (Finsupp.mem_supported ..).mp h
  have hsum : pick k I J q n x = ∑ p ∈ x.support, pick k I J q n (Finsupp.single p (x p)) := by
    rw [← map_sum]; exact congrArg _ (Finsupp.sum_single x).symm
  rw [hsum]
  by_cases e : m = n
  · rw [if_pos e]
    conv_rhs => rw [← Finsupp.sum_single x,Finsupp.sum]
    apply Finset.sum_congr rfl
    intro p hp
    conv_lhs => rw [hh p,map_smul,pick_test,if_pos ((hx p hp).trans e)]
    exact (hh p).symm
  · rw [if_neg e]
    apply Finset.sum_eq_zero
    intro p hp
    rw [hh,map_smul,pick_test,if_neg (fun f => e ((hx p hp).symm.trans f)),smul_zero]

def discrete (d : Module.End k (Test k I J q)) (sq : ∀ x, d (d x)=0)
    (shift : ∀ {n x}, x ∈ inDegree k I J q n → d x ∈ inDegree k I J q (n-1)) :
    Discrete k (Test k I J q) where
  C := inDegree k I J q
  proj := pick k I J q
  image := pick_grade k I J q
  onPiece := pick_piece k I J q
  cover := covered k I J q
  nonpos := by
    intro n x hn hx
    apply Finsupp.support_eq_empty.mp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hi := ((Finsupp.mem_supported ..).mp hx) hp
    change degree I J q p = n at hi
    unfold degree at hi
    omega
  d := d
  sq := sq
  shift := shift

#print axioms pick_piece
#print axioms discrete
end HigherReconstruction.PCDual.GZ.Literal

