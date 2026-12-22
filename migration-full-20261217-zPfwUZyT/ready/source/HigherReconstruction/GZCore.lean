import HigherReconstruction.QDFinal

/-!
# The actual graded alphabet of the complete Ginzburg algebra
-/
noncomputable section
namespace HigherReconstruction.PCDual.GZ
open HigherReconstruction.CompletedFiltration
open HigherReconstruction.CompletedQuotient
open HigherReconstruction.CompletedGinzburg
open HigherReconstruction.CompletedPathProduct (sumCuts sumCuts_congr sumCuts_zero
  sumCuts_only_first wordDegree)
open HigherReconstruction.Moser
open scoped TensorProduct Classical
universe u
variable {k I J : Type u} [Field k] (q : GradedQuiver I J) (e : I)

abbrev Letter (I J : Type u) := (J ⊕ J) ⊕ I

def double : (J ⊕ J) → Letter I J := Sum.inl
def original (a : J) : Letter I J := .inl (.inl a)
def reverse (a : J) : Letter I J := .inl (.inr a)
def time (i : I) : Letter I J := .inr i

/-- The original quiver's degree is ignored. We always start from
its underlying ordinary (ungraded) graph. -/
def gamma : GradedQuiver I (Letter I J) where
  src := Sum.elim (doubled q).src id
  dst := Sum.elim (doubled q).dst id
  deg := Sum.elim (doubled q).deg (fun _ => 2)

theorem survives_double (a : J ⊕ J) :
    survives (gamma q) e (double a) ↔ survives (doubled q) e a := Iff.rfl

theorem survives_original (a : J) :
    survives (gamma q) e (original a) ↔ survives q e a := Iff.rfl

theorem survives_reverse (a : J) :
    survives (gamma q) e (reverse a) ↔ survives q e a := and_comm

theorem survives_time (i : I) :
    survives (gamma q) e (time i) ↔ i ≠ e := ⟨And.left,fun h => ⟨h,h⟩⟩

theorem degrees (a : J) (i : I) :
    (gamma q).deg (original a) = 0 ∧ (gamma q).deg (reverse a) = 1 ∧
    (gamma q).deg (time i) = 2 := ⟨rfl,rfl,rfl⟩

theorem endpoints (a : J) (i : I) :
    (gamma q).src (original a) = q.src a ∧ (gamma q).dst (original a) = q.dst a ∧
    (gamma q).src (reverse a) = q.dst a ∧ (gamma q).dst (reverse a) = q.src a ∧
    (gamma q).src (time i) = i ∧ (gamma q).dst (time i) = i :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem miss_letters {X : Type u} (tag : X → J) (keep : X → Prop)
    (hs : ∀ x, survives q e (tag x) ↔ keep x)
    (p : q.Miss e) (w : List X) (hw : w.map tag = p.val.arrows) :
    Good keep w := by
  by_cases h : p.val.arrows = []
  · have hn : w = [] := List.map_eq_nil_iff.mp (hw.trans h)
    rw [hn];exact good_nil _
  · have hp := (good_not_visit q e p.val h).mpr p.property
    intro x hx
    exact (hs x).mp (hp (tag x) (hw ▸ List.mem_map_of_mem hx))

#print axioms endpoints
#print axioms degrees
#print axioms miss_letters
end HigherReconstruction.PCDual.GZ
