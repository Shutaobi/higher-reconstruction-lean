import HigherReconstruction.OTAction

/-!
# The orbit quotient of sets of Hochschild classes under change of labels
-/
noncomputable section
namespace HigherReconstruction.ResidueDual.Parameter
open scoped Classical
universe u
variable {k R S T : Type u} [Field k] [Ring R] [Ring S] [Ring T]
  [Algebra (O k) R] [Algebra (O k) S] [Algebra (O k) T]
  [Algebra k R] [Algebra k S] [Algebra k T]
  [IsScalarTower k (O k) R] [IsScalarTower k (O k) S] [IsScalarTower k (O k) T]

variable {A : Type u} [Ring A] [Algebra k A] (K : Parameter k A R)
    [IsLocalRing (O k)] (P : Set (Set K.actions.HH3))

def orbitSetoid : Setoid P where
  r x y := ∃ σ : A ≃ₐ[k] A, K.pushed K σ x.val = y.val
  iseqv := {
    refl := fun x => ⟨AlgEquiv.refl,K.pushed_refl _⟩
    symm := by
      rintro x y ⟨σ,e⟩
      exact ⟨σ.symm,by rw [←e,pushed_inverse]⟩
    trans := by
      rintro x y z ⟨σ,e⟩ ⟨τ,h⟩
      exact ⟨σ.trans τ,by rw [←pushed_chain K K K,e,h]⟩ }

def orbitQuotient := Quotient (K.orbitSetoid P)

theorem orbit_unique
    (transitive : ∀ x y : P, ∃ σ : A ≃ₐ[k] A, K.pushed K σ x.val = y.val) :
    Subsingleton (K.orbitQuotient P) := by
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact Quotient.sound (transitive x y)

theorem orbit_one
    (transitive : ∀ x y : P, ∃ σ : A ≃ₐ[k] A, K.pushed K σ x.val = y.val)
    (ne : P.Nonempty) : Nonempty (K.orbitQuotient P ≃ Unit) := by
  letI := orbit_unique K P transitive
  obtain ⟨x,hx⟩ := ne
  let s : K.orbitQuotient P := Quotient.mk (K.orbitSetoid P) ⟨x,hx⟩
  exact ⟨⟨fun _ => (),fun _ => s,fun _ => Subsingleton.elim _ _,fun _ => Subsingleton.elim _ _⟩⟩

#print axioms orbitSetoid
#print axioms orbit_one
end HigherReconstruction.ResidueDual.Parameter
