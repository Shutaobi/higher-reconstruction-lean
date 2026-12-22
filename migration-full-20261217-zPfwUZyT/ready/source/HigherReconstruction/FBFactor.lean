import HigherReconstruction.FBHyp

/-!
# The second matrix and dual lifting are forced by an ambient length-one resolution
-/
noncomputable section
namespace HigherReconstruction.FiniteQuotient.Recognition.Periodic
open scoped Classical
universe u

variable {S R M : Type u} [CommRing S] [CommRing R] [Algebra S R]
  [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower S R M]
  {m n : ℕ}


/-- The A:B dimensions may a priori be different. -/
structure Pair (h : Hyp S R) (m n : ℕ) where
  A : (Fin m → S) →ₗ[S] (Fin n → S)
  B : (Fin n → S) →ₗ[S] (Fin m → S)
  AB : ∀ x, A (B x) = h.w • x
  BA : ∀ x, B (A x) = h.w • x

namespace Hyp
variable (h : Hyp S R)

theorem pair (e : Slice S (Fin m → S) (Fin n → S) M) :
    ∃ d : Pair h m n, d.A = e.i := by
  obtain ⟨B,hB⟩ := e.factor (LinearMap.lsmul S (Fin n → S) h.w)
    (fun x => by change e.p (h.w • x) = _; rw [map_smul,h.annihilate])
  have u : ∀ x, e.i (B x) = h.w • x := hB
  have v : ∀ y, B (e.i y) = h.w • y :=
    fun y => e.inj ((u _).trans (map_smul e.i h.w y).symm)
  exact ⟨⟨e.i,B,u,v⟩,rfl⟩
end Hyp

namespace Pair
variable {h : Hyp S R} (d : Pair h m n)

def flip : Pair h n m := ⟨d.B,d.A,d.BA,d.AB⟩

theorem inj : Function.Injective d.A := by
  intro a b he
  exact h.cancel m ((d.BA a).symm.trans ((congrArg d.B he).trans (d.BA b)))

theorem reduced_exact (x : Fin n → S) :
    h.reduced m (d.B x) = 0 ↔ ∃ y, d.A y = x := by
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := (h.kernel _).mp hx
    exact ⟨y,d.flip.inj ((d.BA y).trans hy)⟩
  · rintro ⟨y,rfl⟩
    rw [d.BA,map_smul,h.annihilate]

theorem dual_lift (v : (Fin m → S) →ₗ[S] R) (hz : ∀ y, v (d.B y) = 0) :
    ∃ g : (Fin n → R) →ₗ[R] R, ∀ x, g (h.reduced n (d.A x)) = v x := by
  obtain ⟨u,hu⟩ := Module.projective_lifting_property h.scalar.p v h.onto
  have e (x) : h.scalar.p (u x) = v x := LinearMap.congr_fun hu x
  obtain ⟨b,hb⟩ := h.scalar.factor (u.comp d.B) (fun y => by rw [LinearMap.comp_apply,e,hz])
  have eq (y) : h.w * b y = u (d.B y) := hb y
  have eq' (x) : b (d.A x) = u x := by
    apply h.reg
    change h.w * b (d.A x) = h.w * u x
    rw [eq,d.BA,map_smul,smul_eq_mul]
  obtain ⟨g,hg⟩ := h.down (h.scalar.p.comp b)
  exact ⟨g,fun x => by rw [hg,LinearMap.comp_apply,eq',e]⟩

#print axioms Hyp.pair
#print axioms reduced_exact
#print axioms dual_lift
end Pair
end HigherReconstruction.FiniteQuotient.Recognition.Periodic

