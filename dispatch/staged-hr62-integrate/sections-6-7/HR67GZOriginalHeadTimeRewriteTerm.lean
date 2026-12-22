import HigherReconstruction.GZValues

/-! An actual rewriting term for the marked time generator with one h at
the first visit, and no h at any later visit (including repeated loops). -/
noncomputable section
namespace HigherReconstruction.PCDual.GZ.Literal
open CompletedQuotient
open scoped Classical
universe u

def originalNoHSlots : (d : List ℕ) → Slots d
  | [] => ()
  | _ :: d => (0, originalNoHSlots d)

theorem originalNoHSlots_count (d : List ℕ) : countH d (originalNoHSlots d) = 0 := by
  induction d with
  | nil => rfl
  | cons r d ih => change 0 + countH d (originalNoHSlots d) = 0; rw [ih]

variable {I J : Type u}

def originalHeadInsertedH (Q : GradedQuiver I J) (e : I)
    (p : Q.Path) (he : p.start = e) : Q.Word e :=
  let hit : Q.Hit e := ⟨p, Or.inl he⟩
  Sum.inl ⟨hit, (1, originalNoHSlots ((Q.deleted e).rest hit))⟩

theorem originalHeadInsertedH_erase (Q : GradedQuiver I J) (e : I)
    (p : Q.Path) (he : p.start = e) :
    Q.erase e (originalHeadInsertedH Q e p he) = p := rfl

theorem originalHeadInsertedH_count (Q : GradedQuiver I J) (e : I)
    (p : Q.Path) (he : p.start = e) :
    Q.hnum e (originalHeadInsertedH Q e p he) = 1 := by
  change 1 + countH _ (originalNoHSlots _) = 1
  rw [originalNoHSlots_count, Nat.add_zero]

variable {k : Type u} [Field k] (q : GradedQuiver I J)

def originalHeadTimePath (e : I) : (gamma q).Path :=
  ⟨e, [time e], ⟨rfl, trivial⟩⟩

def originalHeadMomentPath (e : I) (a : J) (ha : q.src a = e) : (gamma q).Path :=
  ⟨e, [original a, reverse a], ⟨ha, rfl, trivial⟩⟩

/-- In d(h·t_e), the rewrite t_e ↦ a a* contributes -1, with the
actual h retained at the initial original marked vertex. -/
def originalHeadTimeRewriteTerm (e : I) (a : J) (ha : q.src a = e) :
    (gamma q).Term e k (originalHeadInsertedH (gamma q) e (originalHeadMomentPath q e a ha) rfl) where
  input := originalHeadInsertedH (gamma q) e (originalHeadTimePath q e) rfl
  scalar := -1
  rewrite := {
    left := [], right := [], a := time e, middle := [original a], b := reverse a
    start := rfl, before := rfl, after := rfl, ending := ha
    beginning := ⟨original a, [], rfl, ha⟩
    ddeg := rfl }
  sameH := (originalHeadInsertedH_count _ _ _ _).trans (originalHeadInsertedH_count _ _ _ _).symm

theorem originalHeadTimeRewriteTerm_eval (e : I) (a : J) (ha : q.src a = e) :
    (gamma q).evalRow e (Pi.single (originalHeadInsertedH (gamma q) e (originalHeadTimePath q e) rfl) (1 : k))
      [originalHeadTimeRewriteTerm (k:=k) q e a ha] = -1 := by
  simp only [GradedQuiver.evalRow, originalHeadTimeRewriteTerm, Pi.single_eq_same, mul_one, add_zero]

#print axioms originalHeadInsertedH_count
#print axioms originalHeadTimeRewriteTerm
#print axioms originalHeadTimeRewriteTerm_eval
end HigherReconstruction.PCDual.GZ.Literal
end
