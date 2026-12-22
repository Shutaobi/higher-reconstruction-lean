import HigherReconstruction.DiagonalEnrichedExternal

/-! # Simultaneous shifts of the source and target reflect quasi-isomorphisms -/
namespace HigherReconstruction.DiagonalEnriched
noncomputable section
open DiagonalRight DiagonalTower DiagonalWeights
universe u v
variable {Λ : Type u} [CommRing Λ] {Q : Source.{u,v,0} Λ}
    {M N P J : ModuleR Q} {n q t : ℤ}

namespace Wire
variable {C D E F : Cochain.{u,v} Λ} {b : ℤ}

theorem transfer (s : Wire C E b) (r : Wire D F b)
    (f : Chain C D) (g : Chain E F) (hg : Quasi g)
    (sq : ∀ n t e z, g.app n (s.app n t e z) = r.app n t e (f.app t z)) :
    Quasi f := by
  constructor
  · intro t y hy
    let n := t-b
    have e : n+b=t := by unfold n;omega
    obtain ⟨x,hx,w,hw⟩ := hg.lift n (r.app (n+1) (t+1) (shifted e) y)
      (by rw [r.comm,hy,map_zero])
    obtain ⟨z,rfl⟩ := (s.iso (n+1) (t+1) (shifted e)).2 x
    obtain ⟨a,rfl⟩ := (r.iso n t e).2 w
    refine ⟨z,?_,a,?_⟩
    · apply (s.iso _ _ (shifted (shifted e))).1
      rw [← s.comm _ _ (shifted e),hx,map_zero]
    · apply (r.iso _ _ (shifted e)).1
      rw [map_add,← r.comm _ _ e,← sq _ _ (shifted e)]
      exact hw
  · rintro t z hz ⟨a,ha⟩
    let n := t-b
    have e : n+b=t := by unfold n;omega
    obtain ⟨w,hw⟩ := hg.detect n (s.app (n+1) (t+1) (shifted e) z)
      (by rw [s.comm,hz,map_zero]) ⟨r.app n t e a,by rw [r.comm,sq,ha]⟩
    obtain ⟨x,rfl⟩ := (s.iso n t e).2 w
    refine ⟨x,(s.iso _ _ (shifted e)).1 ?_⟩
    rw [← s.comm _ _ e,hw]

#print axioms transfer
end Wire
end
end HigherReconstruction.DiagonalEnriched
