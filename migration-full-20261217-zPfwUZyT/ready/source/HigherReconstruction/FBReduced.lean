import HigherReconstruction.FBFactor

/-!
# Three reduced maps including the induced embedding of the original module
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


variable {h : Hyp S R} {e : Slice S (Fin m → S) (Fin n → S) M} {d : Pair h m n}

/-- M → R^m → R^n → M, with all three comparison squares. -/
structure Reduced (e : Slice S (Fin m → S) (Fin n → S) M) (d : Pair h m n) where
  first : d.A = e.i
  j : M →ₗ[R] (Fin m → R)
  a : (Fin m → R) →ₗ[R] (Fin n → R)
  p : (Fin n → R) →ₗ[R] M
  jp : ∀ y, j (e.p y) = h.reduced m (d.B y)
  aa : ∀ x, a (h.reduced m x) = h.reduced n (d.A x)
  pp : ∀ y, p (h.reduced n y) = e.p y

theorem reduced_of (first : d.A = e.i) : Nonempty (Reduced e d) := by
  obtain ⟨a,ha⟩ := h.down ((h.reduced n).comp d.A)
  obtain ⟨p,hp⟩ := h.down e.p
  obtain ⟨u,hu⟩ := e.descend ((h.reduced m).comp d.B) (fun x => by
    rw [LinearMap.comp_apply,← first,d.BA,map_smul,h.annihilate])
  obtain ⟨j,hj⟩ := h.change u
  exact ⟨⟨first,j,a,p,fun y => (hj _).trans (hu y),ha,hp⟩⟩

namespace Reduced
omit [IsScalarTower S R M]
variable (r : Reduced e d)

theorem inj : Function.Injective r.j := by
  apply (injective_iff_map_eq_zero r.j).mpr
  intro y hy
  obtain ⟨x,rfl⟩ := e.onto y
  rw [r.jp,d.reduced_exact,r.first] at hy
  exact (e.exactness x).mpr hy

theorem onto : Function.Surjective r.p := by
  intro x
  obtain ⟨y,rfl⟩ := e.onto x
  exact ⟨_,r.pp y⟩

theorem p_exact (y : Fin n → R) : r.p y = 0 ↔ ∃ x, r.a x = y := by
  obtain ⟨y,rfl⟩ := h.surj n y
  rw [r.pp,e.exactness,←r.first]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,r.aa x⟩
  · rintro ⟨x,hx⟩
    obtain ⟨x,rfl⟩ := h.surj m x
    rw [r.aa] at hx
    apply (d.reduced_exact y).mp
    rw [←r.jp,←r.pp,←hx,r.pp,r.first,e.zero,map_zero]

theorem a_exact (x : Fin m → R) : r.a x = 0 ↔ ∃ z, r.j z = x := by
  obtain ⟨x,rfl⟩ := h.surj m x
  rw [r.aa]
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := (d.flip.reduced_exact x).mp hx
    exact ⟨_,r.jp y⟩
  · rintro ⟨z,hz⟩
    obtain ⟨y,rfl⟩ := e.onto z
    rw [r.jp] at hz
    rw [←r.aa,←hz,r.aa,d.AB,map_smul,h.annihilate]

#print axioms reduced_of
#print axioms inj
#print axioms p_exact
#print axioms a_exact
end Reduced
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

