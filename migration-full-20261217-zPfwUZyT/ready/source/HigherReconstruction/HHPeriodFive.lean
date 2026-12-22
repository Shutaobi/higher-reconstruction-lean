import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Hom.Basic

/-!
# §4.1: five consecutive Hom groups and the negative range

We prove the five-lemma step needed for thick closure. Maps on Hom groups
are actual additive homomorphisms. 'Exact' records exactness at the middle
term; there is no finiteness or uniform cutoff over the perfect category.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

section Five
variable {A B C D E A' B' C' D' E' : Type u}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
  [AddCommGroup A'] [AddCommGroup B'] [AddCommGroup C'] [AddCommGroup D'] [AddCommGroup E']

def Exact (f : A →+ B) (g : B →+ C) : Prop := ∀ x, g x = 0 ↔ ∃ y, f y = x

theorem Exact.zero {f : A →+ B} {g : B →+ C} (h : Exact f g) (x : A) : g (f x) = 0 :=
  (h _).mpr ⟨x,rfl⟩

theorem inj_iff (f : A →+ B) : Function.Injective f ↔ ∀ x, f x = 0 → x = 0 := by
  constructor
  · exact fun h x e => h (e.trans (map_zero f).symm)
  intro h x y e
  exact sub_eq_zero.mp (h (x-y) (by rw [map_sub,e,sub_self]))

theorem five
    {a : A →+ B} {b : B →+ C} {c : C →+ D} {d : D →+ E}
    {a' : A' →+ B'} {b' : B' →+ C'} {c' : C' →+ D'} {d' : D' →+ E'}
    (u : A →+ A') (v : B →+ B') (w : C →+ C') (x : D →+ D') (y : E →+ E')
    (h₁ : Exact a b) (h₂ : Exact b c) (h₃ : Exact c d)
    (l₁ : Exact a' b') (l₂ : Exact b' c') (l₃ : Exact c' d')
    (e₁ : ∀ t, v (a t) = a' (u t)) (e₂ : ∀ t, w (b t) = b' (v t))
    (e₃ : ∀ t, x (c t) = c' (w t)) (e₄ : ∀ t, y (d t) = d' (x t))
    (hu : Function.Surjective u) (hv : Function.Bijective v)
    (hx : Function.Bijective x) (hy : Function.Injective y) : Function.Bijective w := by
  constructor
  · apply (inj_iff w).mpr
    intro t ht
    have h : c t = 0 := hx.injective (by rw [e₃,ht,map_zero,map_zero])
    obtain ⟨s,rfl⟩ := (h₂ t).mp h
    obtain ⟨r,hr⟩ := (l₁ (v s)).mp ((e₂ s).symm.trans ht)
    obtain ⟨q,rfl⟩ := hu r
    rw [← hv.injective ((e₁ q).trans hr)]
    exact h₁.zero q
  · intro t
    obtain ⟨s,hs⟩ := hx.surjective (c' t)
    have h : d s = 0 := hy (by rw [e₄,hs,l₃.zero,map_zero])
    obtain ⟨r,rfl⟩ := (h₃ s).mp h
    have z : c' (t-w r) = 0 := by rw [map_sub,← e₃,hs,sub_self]
    obtain ⟨q,hq⟩ := (l₂ _).mp z
    obtain ⟨p,rfl⟩ := hv.surjective q
    exact ⟨b p+r,by rw [map_add,e₂,hq,sub_add_cancel]⟩

theorem retract
    {i : A →+ B} {p : B →+ A} {i' : A' →+ B'} {p' : B' →+ A'}
    (u : A →+ A') (v : B →+ B') (a : ∀ x, p (i x) = x) (b : ∀ x, p' (i' x) = x)
    (c : ∀ x, v (i x) = i' (u x)) (d : ∀ x, u (p x) = p' (v x))
    (h : Function.Bijective v) : Function.Bijective u := by
  constructor
  · intro x y e
    have z : i x = i y := h.injective (by rw [c,c,e])
    exact (a x).symm.trans ((congrArg p z).trans (a y))
  · intro y
    obtain ⟨x,hx⟩ := h.surjective (i' y)
    exact ⟨p x, by rw [d,hx,b]⟩
end Five

/-- 'false' means sufficiently far to the left, 'true' means all degrees.
In particular the witness N lives *inside* a Hom-pair quantifier. -/
def Range (all : Bool) (P : ℤ → Prop) : Prop :=
  ∃ N : ℤ, ∀ i : ℤ, (all = true ∨ i ≤ N) → P i

namespace Range
variable {all : Bool} {P Q R : ℤ → Prop}

theorem everywhere : Range true P ↔ ∀ i, P i :=
  ⟨fun ⟨_,h⟩ i => h i (.inl rfl), fun h => ⟨0,fun i _ => h i⟩⟩

theorem eventually : Range false P ↔ ∃ N, ∀ i : ℤ, i ≤ N → P i := by
  simp [Range]

theorem translate (h : Range all P) (s : ℤ) (f : ∀ i, P (i+s) → Q i) : Range all Q := by
  obtain ⟨n,t⟩ := h
  exact ⟨n-s,fun i hi => f i (t (i+s) (hi.imp_right fun _ => by omega))⟩

theorem consecutive (h : Range all P) (j : Range all Q)
    (s : ℤ) (f : ∀ i, P i → Q i → P (i+s) → Q (i+s) → R i) : Range all R := by
  obtain ⟨n,a⟩ := h
  obtain ⟨m,b⟩ := j
  refine ⟨min n m - max s 0, fun i hi => f i ?_ ?_ ?_ ?_⟩
  · exact a i (hi.imp_right fun _ => by omega)
  · exact b i (hi.imp_right fun _ => by omega)
  · exact a (i+s) (hi.imp_right fun _ => by omega)
  · exact b (i+s) (hi.imp_right fun _ => by omega)

end Range

end HigherReconstruction.Periodic
