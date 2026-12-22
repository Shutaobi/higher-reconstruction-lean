import HigherReconstruction.D5GeoCechFiniteCover
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Finiteness.Cardinality

/-! Flatness of the actual endomorphism terms. An intersection may carry
a projective (not supplied globally free) module of sections. A splitting
of the module gives a splitting of its endomorphism module, with the
same projector on both sides. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
open Cech
universe u
section
variable {T V W : Type u} [CommRing T] [AddCommGroup V] [Module T V]
    [AddCommGroup W] [Module T W]

def sandwich (i : V →ₗ[T] W) (p : W →ₗ[T] V) :
    Module.End T V →ₗ[T] Module.End T W where
  toFun f := i.comp (f.comp p)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp

theorem sandwich_split (i : V →ₗ[T] W) (p : W →ₗ[T] V) (h : p.comp i = LinearMap.id) :
    (sandwich p i).comp (sandwich i p) = LinearMap.id := by
  have hp (x : V) : p (i x) = x := LinearMap.congr_fun h x
  apply LinearMap.ext
  intro f
  apply LinearMap.ext
  intro x
  change p (i (f (p (i x)))) = f x
  rw [hp,hp]

theorem sandwich_projector (i : V →ₗ[T] W) (p : W →ₗ[T] V) (h : p.comp i = LinearMap.id)
    (f : Module.End T V) :
    (i.comp p) * sandwich i p f * (i.comp p) = sandwich i p f := by
  have hp (x : V) : p (i x) = x := LinearMap.congr_fun h x
  apply LinearMap.ext
  intro x
  change i (p (i (f (p (i (p x)))))) = i (f (p x))
  rw [hp,hp]
end

section
variable (B : Type u) [CommRing B]

theorem flat_fin (T : Type u) [AddCommGroup T] [Module B T] [Module.Flat B T] (n : ℕ) :
    Module.Flat B (Fin n → T) := by
  let e : (Π₀ _ : Fin n, T) ≃ₗ[B] (Fin n → T) := DFinsupp.linearEquivFunOnFintype
  exact Module.Flat.of_linearEquiv e.symm

variable (T V : Type u) [CommRing T] [Algebra B T] [Module.Flat B T]
    [AddCommGroup V] [Module T V] [Module B V] [IsScalarTower B T V]
    [Module.Finite T V] [Module.Projective T V]

theorem end_flat : Module.Flat B (Module.End T V) := by
  obtain ⟨n,p,hp⟩ := Module.Finite.exists_fin' T V
  obtain ⟨i,h⟩ := (Module.Projective.iff_split_of_projective p hp).mp inferInstance
  letI := flat_fin B T n
  letI := flat_fin B (Fin n → T) n
  let e : Module.End T (Fin n → T) ≃ₗ[B] (Fin n → Fin n → T) :=
    (LinearMap.toMatrix' : Module.End T (Fin n → T) ≃ₗ[T] Matrix (Fin n) (Fin n) T).restrictScalars B
      |>.trans (Matrix.ofLinearEquiv B).symm
  letI := Module.Flat.of_linearEquiv e
  apply Module.Flat.of_retract ((sandwich i p).restrictScalars B) ((sandwich p i).restrictScalars B)
  exact congrArg (fun u : Module.End T (Module.End T V) => u.restrictScalars B)
    (sandwich_split i p h)
end

section
variable {B : Type u} [CommRing B] {m : ℕ}
    (E : Finset (Fin m) → Type u) [∀ s, AddCommGroup (E s)] [∀ s, Module B (E s)]
    (T V : Finset (Fin m) → Type u) [∀ s, CommRing (T s)] [∀ s, Algebra B (T s)]
    [∀ s, AddCommGroup (V s)] [∀ s, Module (T s) (V s)]
    [∀ s, Module B (V s)] [∀ s, IsScalarTower B (T s) (V s)]

theorem positive_end_flat
    (flat : ∀ s : Finset (Fin m), s.Nonempty → Module.Flat B (T s))
    (fin : ∀ s : Finset (Fin m), s.Nonempty → Module.Finite (T s) (V s))
    (proj : ∀ s : Finset (Fin m), s.Nonempty → Module.Projective (T s) (V s))
    (chart : ∀ s : Finset (Fin m), s.Nonempty → E s ≃ₗ[B] Module.End (T s) (V s)) (n : ℕ) :
    Module.Flat B (Positive m E n) := by
  apply positive_flat B m E (n:=n)
  intro s hs
  letI := flat s hs
  letI := fin s hs
  letI := proj s hs
  letI := end_flat B (T s) (V s)
  exact Module.Flat.of_linearEquiv (chart s hs)
end

#print axioms sandwich_projector
#print axioms sandwich_split
#print axioms end_flat
#print axioms positive_end_flat
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.ChartLift
