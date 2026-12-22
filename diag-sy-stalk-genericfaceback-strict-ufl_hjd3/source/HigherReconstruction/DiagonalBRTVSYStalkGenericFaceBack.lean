import HigherReconstruction.DiagonalBRTVSYStalkGenericFaceCore

/-!
# The positive-index identities involving the terminal stalk face

The actual recursive merge preserves a separated terminal letter
unless it is the last merge. The last merge combines the last two
letters, and actual source action gives precisely the same term.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore

universe u
variable {R : Type u} [CommRing R]

omit [CommRing R] in
private theorem tuple_tail_snoc (n : ℕ) (u : Fin (n + 1) → R) (r : R) :
    Fin.tail (@Fin.snoc _ (fun _ => R) u r) = @Fin.snoc _ (fun _ => R) (Fin.tail u) r := by
  funext i
  cases i using Fin.lastCases with
  | last =>
      simp only [Fin.tail, Fin.succ_last, Fin.snoc_last]
  | cast i =>
      simp only [Fin.tail, Fin.succ_castSucc, Fin.snoc_castSucc]

omit [CommRing R] in
private theorem tuple_head_snoc (n : ℕ) (u : Fin (n + 1) → R) (r : R) :
    @Fin.snoc _ (fun _ => R) u r 0 = u 0 :=
  @Fin.snoc_castSucc (n + 1) (fun _ => R) r u (0 : Fin (n + 1))

private theorem merge_at_head (n : ℕ) (w : Fin (n + 2) → R) :
    GenericRaw.merge (n + 1) 0 w =
      Fin.cons (w 0 * (Fin.tail w) 0) (Fin.tail (Fin.tail w)) := rfl

private theorem merge_at_tail (n : ℕ) (i : Fin n) (w : Fin (n + 2) → R) :
    GenericRaw.merge (n + 1) i.succ w =
      Fin.cons (w 0) (GenericRaw.merge n i (Fin.tail w)) := rfl

theorem merge_before_back (n : ℕ) (i : Fin n) (u : Fin (n + 1) → R) (r : R) :
    GenericRaw.merge (n + 1) i.castSucc (@Fin.snoc _ (fun _ => R) u r) =
      @Fin.snoc _ (fun _ => R) (GenericRaw.merge n i u) r := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      cases i using Fin.cases with
      | zero =>
          change GenericRaw.merge (n + 2) 0 (@Fin.snoc _ (fun _ => R) u r) =
            @Fin.snoc _ (fun _ => R) (GenericRaw.merge (n + 1) 0 u) r
          simp only [merge_at_head, tuple_head_snoc, tuple_tail_snoc, Fin.cons_snoc_eq_snoc_cons]
      | succ i =>
          change GenericRaw.merge (n + 2) i.castSucc.succ (@Fin.snoc _ (fun _ => R) u r) =
            @Fin.snoc _ (fun _ => R) (GenericRaw.merge (n + 1) i.succ u) r
          simp only [merge_at_tail, tuple_head_snoc, tuple_tail_snoc, ih, Fin.cons_snoc_eq_snoc_cons]

theorem merge_at_back (n : ℕ) (u : Fin (n + 1) → R) (r : R) :
    GenericRaw.merge (n + 1) (Fin.last n) (@Fin.snoc _ (fun _ => R) u r) =
      @Fin.snoc _ (fun _ => R) (Fin.init u) (u (Fin.last n) * r) := by
  induction n with
  | zero =>
      funext i
      have hi : i = Fin.last 0 := Fin.eq_zero i
      rw [hi, Fin.snoc_last]
      change GenericRaw.merge 1 0 (@Fin.snoc _ (fun _ => R) u r) 0 = u 0 * r
      rw [merge_at_head, Fin.cons_zero, tuple_head_snoc, tuple_tail_snoc, Fin.snoc_zero]
  | succ n ih =>
      have hh : (Fin.init u) 0 = u 0 := rfl
      have hd : Fin.init u = Fin.cons (u 0) (Fin.init (Fin.tail u)) := by
        calc
          _ = Fin.cons ((Fin.init u) 0) (Fin.tail (Fin.init u)) :=
            (Fin.cons_self_tail (Fin.init u)).symm
          _ = _ := by rw [hh, Fin.tail_init_eq_init_tail]
      have ht : Fin.tail u (Fin.last n) = u (Fin.last (n + 1)) := by
        simp only [Fin.tail, Fin.succ_last]
      change GenericRaw.merge (n + 2) (Fin.last n).succ (@Fin.snoc _ (fun _ => R) u r) =
        @Fin.snoc _ (fun _ => R) (Fin.init u) (u (Fin.last (n + 1)) * r)
      rw [merge_at_tail, tuple_head_snoc, tuple_tail_snoc, ih, ht, Fin.cons_snoc_eq_snoc_cons, ← hd]

variable (k : Type u) [Field k] [Algebra k R]
variable (M : Coh R) {N : Coh R}

/-- A nonterminal merge passes the back face without changing the
actual source action or the normalized source carrier. -/
theorem adjacent_back (n t : ℕ) (F : WordFun k M N n t) (i : Fin n)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    adjacent k M (n + 1) t (back k M n t F) i.castSucc w x =
      back k M (n + 1) t (adjacent k M n t F i) w x := by
  let q : Fin (n + 1) → R := Fin.init w
  let r : R := w (Fin.last (n + 1))
  have hw : @Fin.snoc _ (fun _ => R) q r = w := Fin.snoc_init_self w
  rw [← hw]
  change F (Fin.init (GenericRaw.merge (n + 1) i.castSucc (@Fin.snoc _ (fun _ => R) q r)))
      (action k M ((GenericRaw.merge (n + 1) i.castSucc (@Fin.snoc _ (fun _ => R) q r)) (Fin.last n)) x) =
    F (GenericRaw.merge n i (Fin.init (@Fin.snoc _ (fun _ => R) q r)))
      (action k M ((@Fin.snoc _ (fun _ => R) q r) (Fin.last (n + 1))) x)
  simp only [merge_before_back, Fin.init_snoc, Fin.snoc_last]

/-- The last merge followed by the back face is the same as
two successive terminal source actions. -/
theorem adjacent_last_back (n t : ℕ) (F : WordFun k M N n t)
    (w : Fin (n + 2) → R) (x : stage k M 0) :
    adjacent k M (n + 1) t (back k M n t F) (Fin.last n) w x =
      back k M (n + 1) t (back k M n t F) w x := by
  let q : Fin (n + 1) → R := Fin.init w
  let r : R := w (Fin.last (n + 1))
  have hw : @Fin.snoc _ (fun _ => R) q r = w := Fin.snoc_init_self w
  rw [← hw]
  change F (Fin.init (GenericRaw.merge (n + 1) (Fin.last n) (@Fin.snoc _ (fun _ => R) q r)))
      (action k M ((GenericRaw.merge (n + 1) (Fin.last n) (@Fin.snoc _ (fun _ => R) q r)) (Fin.last n)) x) =
    F (Fin.init (Fin.init (@Fin.snoc _ (fun _ => R) q r)))
      (action k M ((Fin.init (@Fin.snoc _ (fun _ => R) q r)) (Fin.last n))
        (action k M ((@Fin.snoc _ (fun _ => R) q r) (Fin.last (n + 1))) x))
  simp only [merge_at_back, Fin.init_snoc, Fin.snoc_last]
  exact congrArg (F (Fin.init q)) (action_assoc k M 0 (q (Fin.last n)) r x).symm

#print axioms merge_before_back
#print axioms merge_at_back
#print axioms adjacent_back
#print axioms adjacent_last_back

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore
end
