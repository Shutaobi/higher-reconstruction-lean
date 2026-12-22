import HigherReconstruction.PeifferKoszulOps

/-! # Extending scalars in the lower-bound direction
A free extension preserves projective resolutions on restriction. For
a four-term projective resolution, a hypothetical bound of two forces
a left inverse to the final inclusion. -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A B X : Type u} [Ring A] [Ring B] [AddCommGroup X]

namespace Restriction
variable (j : A →+* B) (k : Type u) [Field k] [Algebra k A] [Module B X]

theorem lower (free : Free j) (n : ℕ) (s : Syzygy B n X) : test j k n X := by
  induction n generalizing X with
  | zero =>
    haveI : Module.Projective B X := s
    letI := scalars j X
    haveI : Module.Projective A X := down j free
    exact fun _ => Embedding.projective_lifts _
  | succ n ih =>
    let p : (X →₀ B) →ₗ[B] X := Finsupp.linearCombination B (id : X → X)
    have hp : Function.Surjective p := fun x => ⟨Finsupp.single x 1,by simp [p]⟩
    let L := LinearMap.ker p
    letI := scalars j X
    letI := scalars j (X →₀ B)
    letI := scalars j L
    haveI : Module.Projective A (X →₀ B) := down j free
    have eq (y : X →₀ B) : map j p y = 0 ↔ ∃ x : L, map j L.subtype x = y :=
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
    exact (ExtTest.shift k n (map j L.subtype) (map j p) L.subtype_injective hp eq).mpr
      (ih (s _ p hp))
end Restriction

variable {P Q R T : Type u} [Module A X] [AddCommGroup P] [Module A P]
  [AddCommGroup Q] [Module A Q] [AddCommGroup R] [Module A R] [AddCommGroup T] [Module A T]

structure LengthThree (A X P Q R T : Type u) [Ring A] [AddCommGroup X] [Module A X]
    [AddCommGroup P] [Module A P] [AddCommGroup Q] [Module A Q] [AddCommGroup R] [Module A R]
    [AddCommGroup T] [Module A T] where
  aug : P →ₗ[A] X
  d₁ : Q →ₗ[A] P
  d₂ : R →ₗ[A] Q
  d₃ : T →ₗ[A] R
  onto : Function.Surjective aug
  first : ∀ x, aug x = 0 ↔ ∃ y, d₁ y = x
  second : ∀ x, d₁ x = 0 ↔ ∃ y, d₂ y = x
  third : ∀ x, d₂ x = 0 ↔ ∃ y, d₃ y = x
  inject : Function.Injective d₃

namespace LengthThree
variable (L : LengthThree A X P Q R T)
def cover₁ : Q →ₗ[A] LinearMap.ker L.aug :=
  L.d₁.codRestrict _ (fun y => (L.first _).mpr ⟨y,rfl⟩)

def cover₂ : R →ₗ[A] LinearMap.ker L.cover₁ :=
  L.d₂.codRestrict _ (fun y => Subtype.ext ((L.second _).mpr ⟨y,rfl⟩))

theorem epi₁ : Function.Surjective L.cover₁ := by
  rintro ⟨x,h⟩
  obtain ⟨y,hy⟩ := (L.first x).mp h
  exact ⟨y,Subtype.ext hy⟩

theorem epi₂ : Function.Surjective L.cover₂ := by
  rintro ⟨x,h⟩
  obtain ⟨y,hy⟩ := (L.second x).mp (congrArg Subtype.val (LinearMap.mem_ker.mp h))
  exact ⟨y,Subtype.ext hy⟩

theorem kernel₃ (z : R) : L.cover₂ z = 0 ↔ ∃ t, L.d₃ t = z :=
  Iff.trans ⟨fun h => congrArg Subtype.val h,fun h => Subtype.ext h⟩ (L.third z)

theorem splits [Module.Projective A P] [Module.Projective A Q] (h : Syzygy A 2 X) :
    ∃ r : R →ₗ[A] T, ∀ t, r (L.d₃ t) = t := by
  haveI : Module.Projective A (LinearMap.ker L.cover₁) :=
    h _ L.aug L.onto _ L.cover₁ L.epi₁
  obtain ⟨s,hs⟩ := Module.projective_lifting_property L.cover₂ LinearMap.id L.epi₂
  let f : R →ₗ[A] LinearMap.range L.d₃ :=
    (LinearMap.id - s.comp L.cover₂).codRestrict _ (fun z => by
      apply (L.kernel₃ _).mp
      rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub]
      exact sub_eq_zero.mpr (LinearMap.congr_fun hs (L.cover₂ z)).symm)
  let e := LinearEquiv.ofInjective L.d₃ L.inject
  refine ⟨e.symm.toLinearMap.comp f,fun t => ?_⟩
  apply L.inject
  change (e (e.symm (f (L.d₃ t)))).val = _
  rw [e.apply_symm_apply]
  change L.d₃ t - s (L.cover₂ (L.d₃ t)) = _
  rw [(L.kernel₃ _).mpr ⟨t,rfl⟩,map_zero,sub_zero]

#print axioms Restriction.lower
#print axioms splits
end LengthThree
end HigherReconstruction.FiniteQuotient
