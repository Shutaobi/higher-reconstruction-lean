import HigherReconstruction.DiagonalBRTVSYStalkGenericTensorDescend

/-!
# The actual unnormalized faces of the stalk coface

Individual faces act on raw tuple functions, not on reduced stage
maps. The signed sum is identified with the normalized coface on the
actual packed words. The front and mixed endpoint cosimplicial
identities are proved using the actual actions.
-/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore

open scoped BigOperators

universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable (M : Coh R) {N : Coh R}

abbrev WordFun (N : Coh R) (n t : ℕ) :=
  (Fin n → R) → stage k M 0 → stage k N t

def readPacked (n t : ℕ) (g : GenericRaw.RowAt k M N n t) : WordFun k M N n t :=
  fun w x => g (GenericRaw.pack k M n w x)

def front (n t : ℕ) (F : WordFun k M N n t) : WordFun k M N (n + 1) t :=
  fun w x => StalkStages.acts k N t (w 0) (F (Fin.tail w) x)

def adjacent (n t : ℕ) (F : WordFun k M N n t) (i : Fin n) : WordFun k M N (n + 1) t :=
  fun w x => F (GenericRaw.merge n i w) x

def back (n t : ℕ) (F : WordFun k M N n t) : WordFun k M N (n + 1) t :=
  fun w x => F (Fin.init w) (action k M (w (Fin.last n)) x)

def face (n t : ℕ) (F : WordFun k M N n t) (i : Fin (n + 2)) : WordFun k M N (n + 1) t :=
  Fin.cases (front k M n t F)
    (fun j => Fin.lastCases (back k M n t F) (adjacent k M n t F) j) i

theorem face_zero (n t : ℕ) (F : WordFun k M N n t) :
    face k M n t F 0 = front k M n t F := by
  simp only [face, Fin.cases_zero]

theorem face_adjacent (n t : ℕ) (F : WordFun k M N n t) (i : Fin n) :
    face k M n t F i.castSucc.succ = adjacent k M n t F i := by
  simp only [face, Fin.cases_succ, Fin.lastCases_castSucc]

theorem face_back (n t : ℕ) (F : WordFun k M N n t) :
    face k M n t F (Fin.last n).succ = back k M n t F := by
  simp only [face, Fin.cases_succ, Fin.lastCases_last]

private theorem actions_value (N : Coh R) (t : ℕ) (r : R) (y : stage k N t) :
    letI : Module R (stage k N t) := (StalkStages.modules k N t).modR
    StalkStages.acts k N t r y = r • y := by
  cases t <;> rfl

theorem action_assoc (N : Coh R) (t : ℕ) (a b : R) (y : stage k N t) :
    StalkStages.acts k N t a (StalkStages.acts k N t b y) =
      StalkStages.acts k N t (a * b) y := by
  letI : Module R (stage k N t) := (StalkStages.modules k N t).modR
  simp only [actions_value, mul_smul]

/-- The classical first pair of composable faces, on the actual raw carrier. -/
theorem front_front (n t : ℕ) (F : WordFun k M N n t) (w : Fin (n + 2) → R)
    (x : stage k M 0) :
    front k M (n + 1) t (front k M n t F) w x =
      adjacent k M (n + 1) t (front k M n t F) 0 w x := by
  have hm : GenericRaw.merge (n + 1) 0 w =
      Fin.cons (w 0 * (Fin.tail w) 0) (Fin.tail (Fin.tail w)) := rfl
  simp only [front, adjacent, hm, Fin.cons_zero, Fin.tail_cons]
  exact action_assoc k N t (w 0) ((Fin.tail w) 0) (F (Fin.tail (Fin.tail w)) x)

/-- The front and back faces commute; source action is on the same x. -/
theorem front_back (n t : ℕ) (F : WordFun k M N n t) (w : Fin (n + 2) → R)
    (x : stage k M 0) :
    front k M (n + 1) t (back k M n t F) w x =
      back k M (n + 1) t (front k M n t F) w x := by
  change StalkStages.acts k N t (w 0)
      (F (Fin.init (Fin.tail w)) (action k M ((Fin.tail w) (Fin.last n)) x)) =
    StalkStages.acts k N t ((Fin.init w) 0)
      (F (Fin.tail (Fin.init w)) (action k M (w (Fin.last (n + 1))) x))
  have hHead : (Fin.init w) 0 = w 0 := rfl
  have hLast : (Fin.tail w) (Fin.last n) = w (Fin.last (n + 1)) := by
    simp only [Fin.tail, Fin.succ_last]
  simp only [hHead, hLast, Fin.tail_init_eq_init_tail]

/-- Exact relation between the recursive final action and the last indexed face. -/
theorem actedWord_last :
    ∀ (n : ℕ) (w : Fin (n + 1) → R) (x : stage k M 0),
      GenericRaw.actedWord k M n w x =
        GenericRaw.pack k M n (Fin.init w) (action k M (w (Fin.last n)) x) := by
  intro n
  induction n with
  | zero =>
      intro w x
      rfl
  | succ n ih =>
      intro w x
      rw [GenericRaw.pack_succ, Fin.tail_init_eq_init_tail]
      change GenericRaw.insert k M n (w 0) (GenericRaw.actedWord k M n (Fin.tail w) x) =
        GenericRaw.insert k M n (w 0)
          (GenericRaw.pack k M n (Fin.init (Fin.tail w)) (action k M (w (Fin.last (n + 1))) x))
      have hLast : (Fin.tail w) (Fin.last n) = w (Fin.last (n + 1)) := by
        simp only [Fin.tail, Fin.succ_last]
      rw [ih, hLast]

/-- Literal signed indexing of the normalized coface on represented words.
It is the negative alternating sum on the unnormalized raw functions. -/
theorem coface_face_sum (n t : ℕ) (g : GenericRaw.RowAt k M N n t)
    (w : Fin (n + 1) → R) (x : stage k M 0) :
    readPacked k M (n + 1) t (GenericTensorDescend.coface k R M n t g) w x =
      -(∑ i : Fin (n + 2), GenericRaw.eps k i.val • face k M n t (readPacked k M n t g) i w x) := by
  change GenericTensorDescend.coface k R M n t g (GenericRaw.pack k M (n + 1) w x) = _
  rw [GenericTensorDescend.coface_pure, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  change -(StalkStages.acts k N t (w 0) (g (GenericRaw.pack k M n (Fin.tail w) x))) +
      (∑ i : Fin n, GenericRaw.eps k i.val • g (GenericRaw.pack k M n (GenericRaw.merge n i w) x)) +
      GenericRaw.eps k n • g (GenericRaw.actedWord k M n w x) = _
  rw [actedWord_last]
  simp only [face_zero, face_adjacent, face_back, Fin.val_zero, Fin.val_succ, Fin.coe_castSucc,
    Fin.val_last, GenericRaw.eps_zero, GenericRaw.eps_succ, one_smul, neg_smul,
    Finset.sum_neg_distrib, front, adjacent, back, readPacked]
  abel

#print axioms action_assoc
#print axioms front_front
#print axioms front_back
#print axioms actedWord_last
#print axioms coface_face_sum

end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.GenericFaceCore
end
