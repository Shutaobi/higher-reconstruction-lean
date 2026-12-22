import Mathlib.Topology.Connected.Clopen
import Mathlib.Algebra.Ring.Hom.Defs

/-!
# The basicness argument on the central surface

A locally constant rank function on the connected resolution detects
the zero summand on a single point of the central surface. This makes
restriction conservative on idempotents; no reflection of isomorphisms
by restriction, nor surjectivity on global sections, is assumed.
-/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry

namespace Summands

variable {A B : Type*} [Ring A] [Ring B] {X : Type*} [TopologicalSpace X]

def Piece (e p : A) : Prop := p*p = p ∧ e*p = p ∧ p*e = p

def Primitive (e : A) : Prop :=
  e*e = e ∧ e ≠ 0 ∧ ∀ p, Piece e p → p = 0 ∨ p = e

def Same (e f : A) : Prop := ∃ u v : A, u*v = e ∧ v*u = f

def Basic {I : Type*} (e : I → A) : Prop :=
  (∀ i, Primitive (e i)) ∧ ∀ i j, Same (e i) (e j) → i = j

structure FiberRank (r : A →+* B) (x₀ : X) where
  rank : A → X → ℕ
  clopen : ∀ p, p*p = p → IsClopen {x | rank p x = 0}
  detect : ∀ p, p*p = p → (∀ x, rank p x = 0) → p = 0
  fiber : ∀ p, p*p = p → r p = 0 → rank p x₀ = 0

variable {r : A →+* B} {x₀ : X} [PreconnectedSpace X] (h : FiberRank r x₀)

include h

theorem zero {p : A} (hp : p*p = p) (he : r p = 0) : p = 0 := by
  apply h.detect p hp
  have eq := (h.clopen p hp).eq_univ ⟨x₀,h.fiber p hp he⟩
  intro x
  exact (show x ∈ {x | h.rank p x = 0} from Set.eq_univ_iff_forall.mp eq x)

theorem primitive {e : A} (he : e*e = e) (h' : Primitive (r e)) : Primitive e := by
  refine ⟨he,fun hz => h'.2.1 (by rw [hz,map_zero]),?_⟩
  intro p hp
  have hr : Piece (r e) (r p) := by
    unfold Piece
    rw [← map_mul,← map_mul,← map_mul,hp.1,hp.2.1,hp.2.2]
    exact ⟨rfl,rfl,rfl⟩
  rcases h'.2.2 _ hr with hz | hz
  · exact Or.inl (zero h hp.1 hz)
  · right
    have hs : (e-p)*(e-p) = e-p := by
      rw [sub_mul,mul_sub,mul_sub,he,hp.2.1,hp.2.2,hp.1,sub_self,sub_zero]
    exact (sub_eq_zero.mp (zero h hs (by rw [map_sub,hz,sub_self]))).symm

theorem basic {I : Type*} {e : I → A} (he : ∀ i, e i*e i = e i)
    (h' : Basic (r ∘ e)) : Basic e := by
  refine ⟨fun i => primitive h (he i) (h'.1 i),?_⟩
  rintro i j ⟨u,v,hu,hv⟩
  exact h'.2 i j ⟨r u,r v,by rw [← map_mul,hu];rfl,by rw [← map_mul,hv];rfl⟩

end Summands

end HigherReconstruction.D5Contact.Formal.Geometry
