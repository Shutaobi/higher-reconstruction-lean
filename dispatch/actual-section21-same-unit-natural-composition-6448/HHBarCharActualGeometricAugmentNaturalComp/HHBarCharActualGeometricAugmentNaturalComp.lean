import HigherReconstruction.DiagonalDGAChange

/-! Composition of the literal restricted natural maps, checked only
on one homogeneous module element at a time. -/
namespace HigherReconstruction
universe u v w s

namespace DiagonalRight
open DiagonalTower
variable {K : Type u} [CommRing K] {Q : Source.{u,v,w} K}

private theorem actualAugChain_eq_of_app {D E : Cochain.{u,v} K} (f g : Chain D E)
    (h : ∀ n (x : D.X n), f.app n x = g.app n x) : f = g := by
  have h' : f.app = g.app := by
    funext n
    exact LinearMap.ext (h n)
  cases f
  cases g
  cases h' <;> rfl

theorem actualAugNatural_eq_of_app {D E : ModuleR Q} (f g : Natural D E)
    (h : ∀ X n (x : (D.c X).X n), (f.atObj X).app n x = (g.atObj X).app n x) :
    f = g := by
  have ha : f.atObj = g.atObj := by
    funext X
    exact actualAugChain_eq_of_app _ _ (h X)
  cases f
  cases g
  cases ha <;> rfl

theorem actualAugNatural_comp_assoc {D E F G : ModuleR Q}
    (h : Natural F G) (g : Natural E F) (f : Natural D E) :
    h.comp (g.comp f) = (h.comp g).comp f := by
  apply actualAugNatural_eq_of_app
  intro X n x
  rfl
end DiagonalRight

namespace DiagonalDGA.Morphism
open DiagonalRight
variable {k : Type u} [Field k] {R : Type v} [CommRing R]
  {φ : k →+* R} {A : Algebra.{u,w} k} {L : Algebra.{v,w} R}
  (α : Morphism φ A L) {M N P : ModuleR L.source}

theorem actualAugResNat_comp (g : Natural N P) (f : Natural M N) :
    α.resNat (g.comp f) = (α.resNat g).comp (α.resNat f) := by
  apply actualAugNatural_eq_of_app
  intro X n x
  rfl

theorem actualAugResNat_post_comp {Q : ModuleR A.source}
    (h : Natural (α.res P) Q) (g : Natural N P) (f : Natural M N) :
    h.comp (α.resNat (g.comp f)) = (h.comp (α.resNat g)).comp (α.resNat f) :=
  (congrArg (fun z : Natural (α.res M) (α.res P) => h.comp z)
    (actualAugResNat_comp α g f)).trans
    (actualAugNatural_comp_assoc h (α.resNat g) (α.resNat f))

theorem actualAugResNat_twoStep_comp
    {κ : Type s} [Field κ] {ψ : κ →+* k} {B : Algebra.{s,w} κ}
    (β : Morphism ψ B A) {Q : ModuleR A.source} {T : ModuleR B.source}
    (f : Natural M N) (g : Natural N P)
    (u : Natural (α.res P) Q) (v : Natural (β.res Q) T) :
    v.comp (β.resNat (u.comp (α.resNat (g.comp f)))) =
      (v.comp (β.resNat (u.comp (α.resNat g)))).comp (β.resNat (α.resNat f)) := by
  have h := congrArg (fun j : Natural (α.res M) Q => v.comp (β.resNat j))
    (actualAugResNat_post_comp α u g f)
  exact h.trans (actualAugResNat_post_comp β v (u.comp (α.resNat g)) (α.resNat f))
end DiagonalDGA.Morphism

#print axioms DiagonalRight.actualAugNatural_comp_assoc
#print axioms DiagonalDGA.Morphism.actualAugResNat_comp
#print axioms DiagonalDGA.Morphism.actualAugResNat_twoStep_comp
end HigherReconstruction
