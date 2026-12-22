import HigherReconstruction.PCTopology

/-!
# Extending binary operations to degreewise inverse limits

At every level one may lift each input separately. Independence of the
lifts follows from simultaneous congruence. No product over word degrees
is introduced. Continuity is joint, not merely separate.
-/
noncomputable section
namespace HigherReconstruction.PCTensor
universe u

structure View (A P : Type u) (J : ℕ → Type u) where
  put : A → P
  out : ∀ j, P → J j
  step : ∀ j, J (j+1) → J j
  natural : ∀ j x, step j (out (j+1) x) = out j x
  onto : ∀ j, Function.Surjective (fun a => out j (put a))
  ext : ∀ x y, (∀ j, out j x = out j y) → x = y
  full : ∀ z : ∀ j, J j, (∀ j, step j (z (j+1)) = z j) → ∃ x, ∀ j, out j x = z j

namespace View
variable {A A' A'' P P' P'' : Type u} {J J' J'' : ℕ → Type u}
variable (C : View A P J) (D : View A' P' J') (E : View A'' P'' J'')

def topology := pointTopology (fun x j => C.out j x)

def choose (j : ℕ) (v : J j) := Classical.choose (C.onto j v)

theorem choose_spec (j : ℕ) (v : J j) : C.out j (C.put (C.choose j v)) = v :=
  Classical.choose_spec (C.onto j v)

variable (f : A → A' → A'')

def Respects : Prop := ∀ j a b x y,
  C.out j (C.put a) = C.out j (C.put b) →
  D.out j (D.put x) = D.out j (D.put y) →
  E.out j (E.put (f a x)) = E.out j (E.put (f b y))

def finite (j : ℕ) (u : J j) (v : J' j) : J'' j :=
  E.out j (E.put (f (C.choose j u) (D.choose j v)))

variable (hf : Respects C D E f)
include hf

theorem finite_eq (j : ℕ) (a : A) (b : A') :
    finite C D E f j (C.out j (C.put a)) (D.out j (D.put b)) = E.out j (E.put (f a b)) :=
  hf j _ _ _ _ (C.choose_spec j _) (D.choose_spec j _)

theorem approx_finite (j : ℕ) (x : P) (y : P') (a : A) (b : A')
    (ha : C.out j x = C.out j (C.put a)) (hb : D.out j y = D.out j (D.put b)) :
    finite C D E f j (C.out j x) (D.out j y) = E.out j (E.put (f a b)) := by
  rw [ha,hb,finite_eq C D E f hf]

theorem lifts (x : P) (y : P') :
    ∃ z, ∀ j, E.out j z = finite C D E f j (C.out j x) (D.out j y) := by
  apply E.full
  intro j
  obtain ⟨a,ha⟩ := C.onto (j+1) (C.out (j+1) x)
  obtain ⟨b,hb⟩ := D.onto (j+1) (D.out (j+1) y)
  have ha' : C.out j x = C.out j (C.put a) :=
    (C.natural j x).symm.trans ((congrArg (C.step j) ha.symm).trans (C.natural j _))
  have hb' : D.out j y = D.out j (D.put b) :=
    (D.natural j y).symm.trans ((congrArg (D.step j) hb.symm).trans (D.natural j _))
  rw [approx_finite C D E f hf (j+1) x y a b ha.symm hb.symm,E.natural]
  exact (approx_finite C D E f hf j x y a b ha' hb').symm

def extend (x : P) (y : P') : P'' := Classical.choose (lifts C D E f hf x y)

theorem extend_out (x : P) (y : P') (j : ℕ) :
    E.out j (extend C D E f hf x y) = finite C D E f j (C.out j x) (D.out j y) :=
  Classical.choose_spec (lifts C D E f hf x y) j

theorem extend_put (a : A) (b : A') :
    extend C D E f hf (C.put a) (D.put b) = E.put (f a b) :=
  E.ext _ _ (fun j => (extend_out C D E f hf _ _ j).trans (finite_eq C D E f hf j a b))

theorem extend_continuous :
    letI := C.topology
    letI := D.topology
    @Continuous (P × P') P'' inferInstance E.topology (fun z => extend C D E f hf z.1 z.2) := by
  letI := C.topology
  letI := D.topology
  apply continuous_point
  intro j
  letI : TopologicalSpace (J j) := ⊥
  letI : TopologicalSpace (J' j) := ⊥
  letI : TopologicalSpace (J'' j) := ⊥
  letI : DiscreteTopology (J j) := discreteTopology_bot _
  letI : DiscreteTopology (J' j) := discreteTopology_bot _
  have he : (fun z : P × P' => E.out j (extend C D E f hf z.1 z.2)) =
      (fun v : J j × J' j => finite C D E f j v.1 v.2) ∘
        (fun z : P × P' => (C.out j z.1, D.out j z.2)) :=
    funext fun z => extend_out C D E f hf _ _ j
  rw [he]
  have cf : Continuous (fun v : J j × J' j => finite C D E f j v.1 v.2) :=
    continuous_of_discreteTopology
  exact cf.comp (((point_continuous (fun x n => C.out n x) j).comp continuous_fst).prodMk
    ((point_continuous (fun y n => D.out n y) j).comp continuous_snd))

#print axioms lifts
#print axioms extend_put
#print axioms extend_continuous
end View
end HigherReconstruction.PCTensor
