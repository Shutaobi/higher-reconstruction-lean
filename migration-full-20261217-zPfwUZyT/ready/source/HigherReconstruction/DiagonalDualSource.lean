import HigherReconstruction.DiagonalIntegerSign

/-!
# The actual dual Koszul source Δᵣ and its arrows

Use the generator-on-the-left convention. Adjoining a dual Koszul
generator of degree +1 changes U into U ⊕ eU with differential
(a,b) ↦ (Da, f a − Db). Its square is the same scalar curvature.
This is the rank-two dual of the two-term Koszul factor, in the basis
with differential +f (negate the usual dual degree-one basis).
The augmentation Δᵣ → Δ and Δᵣ → Δᵣ₊₁ are genuine S-linear maps.
-/

namespace HigherReconstruction.DiagonalDual

noncomputable section
universe u v w

structure Space (S : Type u) [CommRing S] where
  V : Type v
  [group : AddCommGroup V]
  [module : Module S V]

attribute [instance] Space.group Space.module

variable {S : Type u} [CommRing S] {M : Type v} [AddCommGroup M] [Module S M] {J : Type w}

def double (B : Space.{u,v} S) : Space.{u,v} S where
  V := B.V × B.V

def source (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] :
    List J → Space.{u,v} S
  | [] => { V := M }
  | _ :: s => double (source S M s)

abbrev Src (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] (s : List J) :=
  (source S M s).V

def extendD (D : Module.End S M) (a : S) : Module.End S (M × M) :=
  (D.comp (LinearMap.fst _ _ _)).prod
    (a • LinearMap.fst _ _ _ - D.comp (LinearMap.snd _ _ _))

def dualD (D : Module.End S M) (f : J → S) : (s : List J) → Module.End S (Src S M s)
  | [] => D
  | i :: s => extendD (dualD D f s) (f i)

theorem dualD_square (D : Module.End S M) (f : J → S) (s : List J) (p : S)
    (h : ∀ x, D (D x) = p • x) (x : Src S M s) :
    dualD D f s (dualD D f s x) = p • x := by
  induction s with
  | nil => exact h x
  | cons i s ih =>
    apply Prod.ext
    · exact ih x.1
    · change f i • dualD D f s x.1 - dualD D f s (f i • x.1 - dualD D f s x.2) = p • x.2
      rw [map_sub, map_smul, ih, sub_sub_cancel]

def project (S : Type u) [CommRing S] (M : Type v) [AddCommGroup M] [Module S M] :
    (s : List J) → Src S M s →ₗ[S] M
  | [] => LinearMap.id
  | _ :: s => (project S M s).comp (LinearMap.fst _ _ _)

def advance (M : Type v) [AddCommGroup M] [Module S M] (c : J → S) :
    (s : List J) → Module.End S (Src S M s)
  | [] => LinearMap.id
  | i :: s => ((advance M c s).comp (LinearMap.fst _ _ _)).prod
      (c i • (advance M c s).comp (LinearMap.snd _ _ _))

theorem project_D (D : Module.End S M) (f : J → S) (s : List J) (x : Src S M s) :
    project S M s (dualD D f s x) = D (project S M s x) := by
  induction s with
  | nil => rfl
  | cons _ s ih => exact ih x.1

theorem project_advance (c : J → S) (s : List J) (x : Src S M s) :
    project S M s (advance M c s x) = project S M s x := by
  induction s with
  | nil => rfl
  | cons _ s ih => exact ih x.1

theorem advance_D (D : Module.End S M) (f g c : J → S) (h : ∀ i, g i = f i * c i)
    (s : List J) (x : Src S M s) :
    dualD D g s (advance M c s x) = advance M c s (dualD D f s x) := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    apply Prod.ext
    · exact ih x.1
    · change g i • advance M c s x.1 - dualD D g s (c i • advance M c s x.2) =
        c i • advance M c s (f i • x.1 - dualD D f s x.2)
      rw [map_smul, ih, map_sub, map_smul, smul_sub, h, mul_comm (f i), mul_smul]

/-- A map from the doubled source has first and second columns of degrees n
and n+1; this definition is independent of any tensor-Hom comparison. -/
def columns (P : ℤ → Module.End S M → Prop) :
    (s : List J) → ℤ → (Src S M s →ₗ[S] M) → Prop
  | [], n, f => P n f
  | _ :: s, n, f => columns P s n (f.comp (LinearMap.inl _ _ _)) ∧
      columns P s (n+1) (f.comp (LinearMap.inr _ _ _))

#print axioms dualD_square
#print axioms project_D
#print axioms advance_D

end
end HigherReconstruction.DiagonalDual

