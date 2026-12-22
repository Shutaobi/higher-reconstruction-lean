import HigherReconstruction.PeifferSkewTrace

/-! # A third-syzygy theorem for a skew involution with two invertible -/
noncomputable section
namespace HigherReconstruction.FiniteQuotient
universe u
variable {A B X Y : Type u} [Ring A] [Ring B]
  [AddCommGroup X] [Module B X] [AddCommGroup Y] [Module B Y]

namespace SplitTwo
open Restriction
variable {j : A →+* B} (t : SplitTwo j)

theorem split (p : Y →ₗ[B] X) (g : X →+ Y)
    (linear : ∀ a x, g (j a • x) = j a • g x)
    (ret : ∀ x, p (g x) = x) : p.comp (t.average g linear) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  change p (t.half • (g x+t.z • g (t.z • x))) = x
  rw [map_smul,map_add,ret,map_smul,ret,←mul_smul,t.square,one_smul,
    smul_add,← add_smul,t.sum,one_smul]

include t in
theorem up : Reflects j := by
  intro V _ _
  letI := scalars j V
  intro q
  apply Module.Projective.of_lifting_property''
  intro p hp
  letI := scalars j (V →₀ B)
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (map j p)
    (LinearMap.id : V →ₗ[A] V) hp
  have linear (a : A) (x : V) : g (j a • x) = j a • g x := map_smul g a x
  exact ⟨t.average g.toAddMonoidHom linear,
    t.split p g.toAddMonoidHom linear (fun x => LinearMap.congr_fun hg x)⟩

variable (k : Type u) [Field k] [Algebra k A]

theorem test_of_syzygy (n : ℕ) (V : Type u) [AddCommGroup V] [Module A V]
    (s : Syzygy A n V) : ExtTest.Test k A n V := by
  induction n generalizing V with
  | zero =>
    haveI : Module.Projective A V := s
    exact fun _ => Embedding.projective_lifts _
  | succ n ih =>
    let p := Finsupp.linearCombination A (id : V → V)
    have ep : Function.Surjective p := fun x => ⟨Finsupp.single x 1,by simp [p]⟩
    let L := LinearMap.ker p
    have eq (y) : p y = 0 ↔ ∃ x, L.subtype x = y :=
      ⟨fun hy => ⟨⟨y,hy⟩,rfl⟩,fun ⟨x,hx⟩ => hx ▸ x.property⟩
    exact (ExtTest.shift k n L.subtype p L.subtype_injective ep eq).mpr
      (ih L (s _ p ep))

include t k in
theorem third (d : ThirdProjective A) : ThirdProjective B := by
  intro V _ _
  letI := scalars j V
  exact transfer j k t.free t.up 3 (X:=V) (test_of_syzygy k 3 V (d V))

#print axioms up
#print axioms third
end SplitTwo
end HigherReconstruction.FiniteQuotient

