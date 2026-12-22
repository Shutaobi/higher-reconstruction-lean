import HigherReconstruction.HHPeriodSupported
import HigherReconstruction.Spine

/-!
# Object transport in both directions and the support-cut API

Each backward step chooses a preimage up to degree-zero isomorphism.
Finiteness is invariant under that choice by the explicit conjugation
map. The restriction itself uses chain maps along the whole path.
-/
noncomputable section
namespace HigherReconstruction.Periodic

universe u v w z

namespace Cat
namespace Path
variable {k : Type u} [Field k] {X Y : World.{u,v} k}

structure Images (X Y : World.{u,v} k) where
  f : X.O → Y.O
  g : Y.O → X.O
  forward : ∀ x, X.G.FiniteEnd k x ↔ Y.G.FiniteEnd k (f x)
  backward : ∀ y, Y.G.FiniteEnd k y ↔ X.G.FiniteEnd k (g y)

def images (p : Path X Y) : Images X Y := by
  induction p with
  | @forward X Y f F a q =>
    have e := a.quasi_iff.mp q
    have b := e.1.finite_iff a.linear
    refine ⟨f,fun y => Classical.choose (e.2 y),b,?_⟩
    intro y
    obtain ⟨i⟩ := Classical.choose_spec (e.2 y)
    exact ((b _).trans (i.finite_iff k)).symm
  | symm _ h => exact ⟨h.g,h.f,h.backward,h.forward⟩
  | comp _ _ a b =>
    exact ⟨b.f ∘ a.f,a.g ∘ b.g,fun x => (a.forward x).trans (b.forward _),
      fun y => (b.backward y).trans (a.backward _)⟩

end Path

namespace Rep.Geometry
variable {k R : Type u} [Field k] [CommRing R] [Algebra k R]
  [IsNoetherianRing R] [IsLocalRing R]
  {O : Type v} {C : Cat.{u} O} [Enriched k C]

variable [FiniteDimensional k (R ⧸ IsLocalRing.maximalIdeal R)]
  {R' : Type u} [CommRing R'] [Algebra k R'] [IsNoetherianRing R'] [IsLocalRing R']
  [FiniteDimensional k (R' ⧸ IsLocalRing.maximalIdeal R')]
  {O' : Type v} {C' : Cat.{u} O'} [Enriched k C']
  {ρ : Rep k R O} {ρ' : Rep k R' O'} {K : O} {K' : O'}

def supportCut (g : ρ.Geometry C K) (g' : ρ'.Geometry C' K') (B : DG k C) (B' : DG k C') :
    Spine.SupportCut (Path B.world B'.world)
      (Path (B.full (C.thickOf K)).world (B'.full (C'.thickOf K')).world) where
  Left := O
  Right := O'
  supported₁ := C.thickOf K
  supported₂ := C'.thickOf K'
  finiteEnd₁ := C.FiniteEnd k
  finiteEnd₂ := C'.FiniteEnd k
  characterize₁ X := (Rep.cut g.residue g.order g.stable X).symm
  characterize₂ Y := (Rep.cut g'.residue g'.order g'.stable Y).symm
  action p := p.images.f
  preserve p := p.images.forward
  restrict p _ := ⟨g.restricted g' p⟩

end Rep.Geometry
end Cat

end HigherReconstruction.Periodic
