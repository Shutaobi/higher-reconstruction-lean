import HigherReconstruction.PeifferExtCyclic

/-! # Restriction along a possibly noncentral free ring extension -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A B X Y : Type u} [Ring A] [Ring B]
  [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]

namespace Restriction
variable (j : A →+* B)

abbrev scalars (X : Type u) [AddCommGroup X] [Module B X] : Module A X :=
  Module.compHom X j

def map (f : X →ₗ[B] Y) :
    letI := scalars j X
    letI := scalars j Y
    X →ₗ[A] Y := by
  letI := scalars j X
  letI := scalars j Y
  exact {
    toFun := f
    map_add' := map_add f
    map_smul' := fun a x => map_smul f (j a) x }

def Free : Prop := letI := scalars j B; Module.Free A B

theorem down (free : Free j) [Module.Projective B X] :
    letI := scalars j X; Module.Projective A X := by
  letI := scalars j X
  letI := scalars j B
  letI : Module.Free A B := free
  let q := Finsupp.linearCombination B (id : X → X)
  have onto : Function.Surjective q := fun x => ⟨Finsupp.single x 1,by simp [q]⟩
  obtain ⟨u,hu⟩ := Module.projective_lifting_property q LinearMap.id onto
  haveI : Module.Projective A (X →₀ B) := inferInstance
  exact Module.Projective.of_split (map j u) (map j q)
    (LinearMap.ext fun x => LinearMap.congr_fun hu x)

def Reflects : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module B V],
    letI := scalars j V
    Module.Projective A V → Module.Projective B V

def test (k : Type u) [Field k] [Algebra k A] (n : ℕ) (V : Type u)
    [AddCommGroup V] [Module B V] : Prop :=
  letI := scalars j V
  ExtTest.Test k A n V

variable (k : Type u) [Field k] [Algebra k A]
theorem transfer (free : Free j) (up : Reflects j)
    (n : ℕ) (d : test j k n X) : Syzygy B n X := by
  induction n generalizing X with
  | zero =>
    letI := scalars j X
    exact up X (ExtTest.low k d)
  | succ n ih =>
    intro P _ _ _ p hp
    let L := LinearMap.ker p
    letI := scalars j X
    letI := scalars j P
    letI := scalars j L
    haveI : Module.Projective A P := down j free
    have eq (y : P) : map j p y = 0 ↔ ∃ x, map j L.subtype x = y :=
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
    exact ih ((ExtTest.shift k n (map j L.subtype) (map j p)
      L.subtype_injective hp eq).mp d)

#print axioms down
#print axioms transfer
end Restriction
end HigherReconstruction.FiniteQuotient

