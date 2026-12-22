import HigherReconstruction.DiagonalBRTVSYStalkGenericRaw

/-! Simplicial indices for the actual normalized word model. Appending
a tail coefficient commutes with every earlier internal merge. The
last merge is the original right action on the free coefficient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31

open GenericRaw (merge pack actedWord)
universe u
variable (k : Type u) [Field k] (R : Type u) [CommRing R] [Algebra k R]

private theorem cons_head_tail31 {p : ℕ} (w : Fin (p+1) → R) :
    Fin.cons (w 0) (Fin.tail w) = w := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact Fin.cons_zero ..
  · exact Fin.cons_succ ..

theorem snoc_head_tail31 {p : ℕ} (w : Fin (p+1) → R) (a : R) :
    Fin.snoc w a = Fin.cons (w 0) (Fin.snoc (Fin.tail w) a) := by
  calc
    _ = Fin.snoc (Fin.cons (w 0) (Fin.tail w)) a :=
      congrArg (fun w' : Fin (p+1) → R => Fin.snoc w' a) (cons_head_tail31 R w).symm
    _ = _ := (Fin.cons_snoc_eq_snoc_cons (w 0) (Fin.tail w) a).symm

theorem tail_snoc31 {p : ℕ} (w : Fin (p+1) → R) (a : R) :
    Fin.tail (Fin.snoc w a) = Fin.snoc (Fin.tail w) a := by
  rw [snoc_head_tail31 R w a, Fin.tail_cons]

private theorem init_cons31 {p : ℕ} (r : R) (w : Fin (p+1) → R) :
    Fin.init (Fin.cons r w) = Fin.cons r (Fin.init w) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change Fin.cons r w j.succ.castSucc = Fin.cons r (Fin.init w) j.succ
    simp only [Fin.castSucc_succ, Fin.cons_succ, Fin.init]

theorem merge_snoc_early31 :
    ∀ (p : ℕ) (i : Fin p) (w : Fin (p+1) → R) (a : R),
      merge (p+1) i.castSucc (Fin.snoc w a) = Fin.snoc (merge p i w) a := by
  intro p
  induction p with
  | zero => intro i; exact Fin.elim0 i
  | succ p ih =>
    intro i w a
    have hw := cons_head_tail31 R w
    rw [← hw, ← Fin.cons_snoc_eq_snoc_cons]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [show (0 : Fin (p+1)).castSucc = (0 : Fin ((p+1)+1)) from rfl,
        GenericRaw.merge_zero_cons, GenericRaw.merge_zero_cons,
        ← Fin.cons_snoc_eq_snoc_cons, tail_snoc31 R]
      have hx : Fin.snoc (Fin.tail w) a 0 = (Fin.tail w) 0 := by
        rw [snoc_head_tail31 R (Fin.tail w) a, Fin.cons_zero]
      rw [hx]
    · rw [Fin.castSucc_succ, GenericRaw.merge_succ_cons, GenericRaw.merge_succ_cons,
        ih j (Fin.tail w) a]
      exact Fin.cons_snoc_eq_snoc_cons _ _ _

theorem merge_snoc_last31 :
    ∀ (p : ℕ) (w : Fin (p+1) → R) (a : R),
      merge (p+1) (Fin.last p) (Fin.snoc w a) =
        Fin.snoc (Fin.init w) (w (Fin.last p) * a) := by
  intro p
  induction p with
  | zero =>
    intro w a
    funext j
    rw [show j = (0 : Fin 1) from Subsingleton.elim _ _,
      show Fin.last 0 = (0 : Fin 1) from rfl,
      snoc_head_tail31 R w a, GenericRaw.merge_zero_cons]
    simp only [Fin.cons_zero, Fin.snoc_zero]
  | succ p ih =>
    intro w a
    let v : Fin (p+1) → R := Fin.tail w
    have hin : Fin.init w = Fin.cons (w 0) (Fin.init v) := by
      calc
        _ = Fin.init (Fin.cons (w 0) v) :=
          congrArg (fun z : Fin ((p+1)+1) → R => Fin.init z) (cons_head_tail31 R w).symm
        _ = _ := init_cons31 R _ _
    have hl : w (Fin.last (p+1)) = v (Fin.last p) := rfl
    rw [hin, hl, snoc_head_tail31 R w a, ← Fin.succ_last p,
      GenericRaw.merge_succ_cons, ih (Fin.tail w) a]
    exact Fin.cons_snoc_eq_snoc_cons _ _ _

theorem actedWord_pack_init31 (M : Coh R) :
    ∀ (p : ℕ) (w : Fin (p+1) → R) (x : stage k M 0),
      actedWord k M p w x = pack k M p (Fin.init w) (action k M (w (Fin.last p)) x) := by
  intro p
  induction p with
  | zero => intro w x; rfl
  | succ p ih =>
    intro w x
    rw [← cons_head_tail31 R w, GenericRaw.actedWord_cons, init_cons31 R,
      GenericRaw.pack_cons, ← Fin.succ_last p, Fin.cons_succ, ih]

#print axioms snoc_head_tail31
#print axioms tail_snoc31
#print axioms merge_snoc_early31
#print axioms merge_snoc_last31
#print axioms actedWord_pack_init31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.FreeLineBar31
end
