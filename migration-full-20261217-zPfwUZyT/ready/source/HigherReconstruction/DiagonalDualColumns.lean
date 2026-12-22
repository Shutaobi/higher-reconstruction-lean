import HigherReconstruction.DiagonalDualSource

/-!
# Explicit graded tensor-Hom coordinates for the dual Koszul source

An element (x,y) of the signed cone in degree n is sent to the map with
columns (x, (−1)^(n+1) y). This is a linear bijection onto the degree-n
maps characterized by restriction to the two summands of every dual factor.
-/

namespace HigherReconstruction.DiagonalDual

noncomputable section
open DiagonalPowerBoxes DiagonalTower DiagonalWeights

section Linear
variable {Λ S N M X Y : Type*} [CommRing Λ] [CommRing S] [Algebra Λ S]
    [AddCommGroup M] [Module S M] [Module Λ M] [IsScalarTower Λ S M]
    [AddCommGroup N] [Module S N] [AddCommGroup X] [AddCommGroup Y] [Module Λ X] [Module Λ Y]

theorem twist_twice {P : Type*} [AddCommGroup P] (n : ℤ) (x : P) :
    twist n (twist n x) = x := by unfold twist; split <;> simp

theorem twist_apply (n : ℤ) (f : N →ₗ[S] M) (x : N) :
    (twist n f) x = twist n (f x) := by unfold twist; split <;> rfl

def pairMap (n : ℤ) (p : X →ₗ[Λ] (N →ₗ[S] M)) (q : Y →ₗ[Λ] (N →ₗ[S] M)) :
    (X × Y) →ₗ[Λ] ((N × N) →ₗ[S] M) where
  toFun z := (p z.1).coprod (twist (n+1) (q z.2))
  map_add' a b := by
    apply LinearMap.ext
    intro u
    unfold twist
    split <;> simp only [Prod.fst_add, Prod.snd_add, LinearMap.coprod_apply, LinearMap.add_apply,
      LinearMap.neg_apply, map_add] <;> abel
  map_smul' c a := by
    apply LinearMap.ext
    intro u
    unfold twist
    split <;> simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.coprod_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, map_smul, RingHom.id_apply, smul_add, smul_neg]

theorem first_pair (n : ℤ) (p : X →ₗ[Λ] (N →ₗ[S] M)) (q : Y →ₗ[Λ] (N →ₗ[S] M)) (z : X × Y) :
    (pairMap n p q z).comp (LinearMap.inl _ _ _) = p z.1 := by
  apply LinearMap.ext
  intro u
  change (p z.1) u + (twist (n+1) (q z.2)) 0 = _
  rw [map_zero, add_zero]

theorem second_pair (n : ℤ) (p : X →ₗ[Λ] (N →ₗ[S] M)) (q : Y →ₗ[Λ] (N →ₗ[S] M)) (z : X × Y) :
    (pairMap n p q z).comp (LinearMap.inr _ _ _) = twist (n+1) (q z.2) := by
  apply LinearMap.ext
  intro u
  change (p z.1) 0 + (twist (n+1) (q z.2)) u = _
  rw [map_zero, zero_add]

theorem pair_inj (n : ℤ) {p : X →ₗ[Λ] (N →ₗ[S] M)} {q : Y →ₗ[Λ] (N →ₗ[S] M)}
    (hp : Function.Injective p) (hq : Function.Injective q) :
    Function.Injective (pairMap n p q) := by
  intro x y h
  apply Prod.ext
  · apply hp
    rw [← first_pair n p q x, h, first_pair]
  · apply hq
    have hs : twist (n+1) (q x.2) = twist (n+1) (q y.2) := by
      rw [← second_pair n p q x, h, second_pair]
    simpa only [twist_twice] using congrArg (twist (n+1)) hs

theorem pair_range (n : ℤ) (p : X →ₗ[Λ] (N →ₗ[S] M)) (q : Y →ₗ[Λ] (N →ₗ[S] M))
    (f : (N × N) →ₗ[S] M) :
    ((∃ x, p x = f.comp (LinearMap.inl _ _ _)) ∧ (∃ y, q y = f.comp (LinearMap.inr _ _ _))) ↔
    ∃ z, pairMap n p q z = f := by
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    refine ⟨(x,twist (n+1) y), ?_⟩
    change (p x).coprod (twist (n+1) (q (twist (n+1) y))) = _
    rw [twist_map, twist_twice, hx, hy, LinearMap.coprod_comp_inl_inr]
  · rintro ⟨z,rfl⟩
    exact ⟨⟨z.1,(first_pair _ _ _ _).symm⟩, ⟨twist (n+1) z.2, by rw [twist_map, second_pair]⟩⟩

end Linear

universe u v w t l
variable {A : Type u} {J : Type v} {S : Type w} {M : Type t} [CommRing A] [CommRing S]
    [Algebra (R A J) S] [AddCommGroup M] [Module S M] [Module (R A J) M]
    [IsScalarTower (R A J) S M] {E : Cochain.{max u v,l} (R A J)}
    (φ : ∀ n, E.X n →ₗ[R A J] Module.End S M)

def realize (r : ℕ) : ∀ (s : List J) (n : ℤ),
    (koszul E r s).X n →ₗ[R A J] (Src S M s →ₗ[S] M)
  | [], n => φ n
  | _ :: s, n => pairMap n (realize r s n) (realize r s (n+1))

theorem realize_injective (h : ∀ n, Function.Injective (φ n)) (r : ℕ) (s : List J) (n : ℤ) :
    Function.Injective (realize φ r s n) := by
  induction s generalizing n with
  | nil => exact h n
  | cons i s ih => exact pair_inj n (ih n) (ih (n+1))

theorem realize_range (P : ℤ → Module.End S M → Prop)
    (h : ∀ n f, P n f ↔ ∃ x, φ n x = f)
    (r : ℕ) (s : List J) (n : ℤ) (g : Src S M s →ₗ[S] M) :
    columns P s n g ↔ ∃ x, realize φ r s n x = g := by
  induction s generalizing n with
  | nil => exact h n g
  | cons i s ih =>
    rw [columns, ih, ih]
    exact pair_range n (realize φ r s n) (realize φ r s (n+1)) g

theorem realize_entry (r : ℕ) (s : List J) (n : ℤ) (x : E.X n) :
    realize φ r s n ((entry E r s).app n x) = (φ n x).comp (project S M s) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    apply LinearMap.ext
    intro u
    change realize φ r s n ((entry E r s).app n x) u.1 +
      (twist (n+1) (realize φ r s (n+1) 0)) u.2 = φ n x (project S M s u.1)
    rw [ih, map_zero]
    unfold twist
    split <;> simp

#print axioms realize_injective
#print axioms realize_range
#print axioms realize_entry
end
end HigherReconstruction.DiagonalDual

