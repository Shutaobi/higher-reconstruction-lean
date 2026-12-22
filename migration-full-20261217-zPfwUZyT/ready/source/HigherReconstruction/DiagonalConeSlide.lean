import HigherReconstruction.DiagonalConeTriangle
import HigherReconstruction.DiagonalKoszulTower

/-!
# Move a single Koszul axis past all the other axes

The double-shift component picks up a minus sign. This makes the
change of order a chain isomorphism on the nose, not a permutation of
unsigned terms of the underlying modules.
-/

namespace HigherReconstruction.DiagonalTriangle
noncomputable section
open DiagonalTower
universe u v
variable {Λ : Type u} [CommRing Λ] {D E : Cochain.{u,v} Λ}

def liftCone (a : Λ) (f : Chain D E) : Chain (cone D a) (cone E a) where
  app n := (f.app n).prodMap (f.app (n+1))
  comm n z := by
    apply Prod.ext
    · change E.d n (f.app n z.1) + a • f.app (n+1) z.2 = f.app (n+1) (D.d n z.1+a • z.2)
      rw [f.comm,map_add,map_smul]
    · change -E.d (n+1) (f.app (n+1) z.2) = f.app (n+1+1) (-D.d (n+1) z.2)
      rw [f.comm,map_neg]

theorem liftCone_bij (a : Λ) (f : Chain D E) (hf : ∀ n, Function.Bijective (f.app n))
    (n : ℤ) : Function.Bijective ((liftCone a f).app n) := by
  constructor
  · intro x y h
    exact Prod.ext ((hf n).1 (congrArg Prod.fst h)) ((hf (n+1)).1 (congrArg Prod.snd h))
  · intro y
    obtain ⟨x,hx⟩ := (hf n).2 y.1
    obtain ⟨w,hw⟩ := (hf (n+1)).2 y.2
    exact ⟨(x,w),Prod.ext hx hw⟩

variable (E : Cochain.{u,v} Λ)

def swapAxes (a b : Λ) : Chain (cone (cone E a) b) (cone (cone E b) a) where
  app _ := {
    toFun z := ((z.1.1,z.2.1),(z.1.2,-z.2.2))
    map_add' _ _ := by
      exact Prod.ext rfl (Prod.ext rfl (neg_add _ _))
    map_smul' _ _ := by
      exact Prod.ext rfl (Prod.ext rfl (smul_neg _ _).symm) }
  comm n z := by
    apply Prod.ext
    · apply Prod.ext
      · change E.d n z.1.1 + b • z.2.1 + a • z.1.2 =
          E.d n z.1.1 + a • z.1.2 + b • z.2.1
        abel
      · change -E.d (n+1) z.2.1 + a • (-z.2.2) = -(E.d (n+1) z.2.1 + a • z.2.2)
        rw [smul_neg,neg_add]
    · apply Prod.ext
      · change -(E.d (n+1) z.1.2 + b • (-z.2.2)) = -E.d (n+1) z.1.2 + b • z.2.2
        rw [smul_neg,neg_add,neg_neg]
      · change - -E.d (n+1+1) (-z.2.2) = -(- -E.d (n+1+1) z.2.2)
        rw [map_neg]

theorem swap_twice (a b : Λ) (n : ℤ) (z : (cone (cone E a) b).X n) :
    (swapAxes E b a).app n ((swapAxes E a b).app n z) = z :=
  Prod.ext rfl (Prod.ext rfl (neg_neg _))

theorem swap_bij (a b : Λ) (n : ℤ) : Function.Bijective ((swapAxes E a b).app n) :=
  ⟨Function.LeftInverse.injective (swap_twice E a b n),
   Function.RightInverse.surjective (swap_twice E b a n)⟩

def tensor : List Λ → Cochain.{u,v} Λ
  | [] => E
  | a :: s => cone (tensor s) a

def slide (x : Λ) : (s : List Λ) → Chain (tensor (cone E x) s) (cone (tensor E s) x)
  | [] => Chain.id _
  | a :: s => (swapAxes (tensor E s) x a).comp (liftCone a (slide x s))

theorem slide_bij (x : Λ) (s : List Λ) (n : ℤ) :
    Function.Bijective ((slide E x s).app n) := by
  induction s generalizing n with
  | nil => exact Function.bijective_id
  | cons a s ih =>
    exact (swap_bij (tensor E s) x a n).comp (liftCone_bij a (slide E x s) ih n)

theorem bij_quasi (f : Chain D E) (h : ∀ n, Function.Bijective (f.app n)) : Quasi f := by
  apply Cover.quasi
  refine ⟨fun n => (h n).2,?_⟩
  intro n x _ hx
  have he := (h _).1 (hx.trans (map_zero _).symm)
  exact ⟨0,(map_zero _).trans he.symm,map_zero _⟩

#print axioms swap_twice
#print axioms slide_bij
#print axioms bij_quasi
end
end HigherReconstruction.DiagonalTriangle
