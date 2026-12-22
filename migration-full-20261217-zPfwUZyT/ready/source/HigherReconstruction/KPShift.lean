import HigherReconstruction.KPUnits

/-! For both finite presentations in §3.2 choose actual shifts of E,T.
A repeated slot may point to the same object. The zero shifts are the
original marked objects, not unspecified isomorphic replacements. -/
noncomputable section
namespace HigherReconstruction.PointRecovery.Morita
universe u w
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4300
variable {k : Type u} [Field k] {C D : Category.{u,u,w} k}
  {r : Route C D} {x : C.Obj} {y T : D.Obj}

def anchor {S : Type w} (y T : S) : Bool → S
  | false => y
  | true => T

theorem anchor_mem {S : Type w} (y T : S) (e : Bool) :
    anchor y T e = y ∨ anchor y T e = T := by cases e <;> simp [anchor]

structure ShiftRows (D : Category.{u,u,w} k) (y T : D.Obj) where
  obj : Bool → ℤ → D.Obj
  mark : ∀ e, obj e 0 = anchor y T e
  shift : ∀ e n, D.dg.Shift (obj e n) (anchor y T e) n
  alive : ∀ e n, D.dg.ident (obj e n) ≠ 0
  finite : ∀ e i f j n, FiniteDimensional k (D.dg.Hom (obj e i) (obj f j) n)

theorem Selected.shift_rows (h : Selected r x y T) (s : D.dg.Shifts)
    (hx : C.dg.ident x ≠ 0) (hy : D.dg.ident y ≠ 0) :
    Nonempty (ShiftRows D y T) := by
  classical
  have mark : ∀ (a : D.Obj) (n : ℤ), ∃ z, (n = 0 → z = a) ∧ D.dg.Shift z a n := by
    intro a n
    by_cases hn : n = 0
    · subst n
      exact ⟨a,fun _ => rfl,D.dg.ident a,D.dg.ident a,
        (Table.unitH (D.dg.ident a)).1,(Table.unitH (D.dg.ident a)).2⟩
    obtain ⟨z,hz⟩ := s a n
    exact ⟨z,fun g => (hn g).elim,hz⟩
  let z (a : D.Obj) (n : ℤ) := (mark a n).choose
  have hz (a : D.Obj) (n : ℤ) : n = 0 → z a n = a := (mark a n).choose_spec.1
  have sh (a : D.Obj) (n : ℤ) : D.dg.Shift (z a n) a n := (mark a n).choose_spec.2
  refine ⟨fun e i => z (anchor y T e) i,fun e => hz _ _ rfl,fun e n => sh _ _,?_,?_⟩
  · intro e i
    apply (sh _ _).alive
    cases e
    · exact hy
    · exact (r.unit_alive h.marked).mp hx
  · intro e i f j n
    exact h.finite.shifted (anchor_mem y T e) (anchor_mem y T f)
      (sh _ _).split_mark (sh _ _).split_mark n

theorem ShiftRows.marks_live (h : ShiftRows D y T) :
    D.dg.ident y ≠ 0 ∧ D.dg.ident T ≠ 0 := by
  have e := h.alive false 0
  have f := h.alive true 0
  rw [h.mark] at e f
  exact ⟨e,f⟩

#print axioms anchor_mem
#print axioms Selected.shift_rows
#print axioms ShiftRows.marks_live
end HigherReconstruction.PointRecovery.Morita
end
