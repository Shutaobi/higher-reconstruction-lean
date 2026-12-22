import HigherReconstruction.HHRebaseDelta

/-!
# Three-dimensional extension for any isomorphism of minimal P₁ sections

No common H⁰ ring, no a priori identification of labels, no assumption
on the inverse map, no resolution data.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


variable {Q₁ J₁ : Type u} [Ring Q₁] [Algebra k Q₁] {U₁ : Model k J₁ R}
  {P₁ : DGSide U₁ Q₁} {P₂ : DGSide U Q}
  (t : Transition M U₁) (s : Transition N U)
  (qi : Function.Bijective (Unary.onH (M.d₁_unary U₁ t.amap)))
  (qi' : Function.Bijective (Unary.onH (N.d₁_unary U s.amap)))
  (m : ∀ a, M.m [a] = 0) (n : ∀ b, N.m [b] = 0)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (above : Intrinsic.Above P₁ 3) (above' : Intrinsic.Above P₂ 3)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))

set_option maxHeartbeats 1500000 in
include qi qi' m n coords coords' fg fg' roots above above' residue in
theorem three (delta : TopDelta P₁ 3) (delta' : TopDelta P₂ 3)
    (a : Arrow (Cut.model M m (show -2 ≤ (-1:ℤ) by decide))
      (Cut.model N n (show -2 ≤ (-1:ℤ) by decide)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let h : -2 ≤ (-1:ℤ) := by decide
    let ψ := stagePhi m n h a coords coords' iso
    Extension ψ m n h a := by
  intro h ψ
  exact (postnikov t s qi qi' m n 3 (by decide) coords coords' fg fg' above above'
    roots Z residue a z iso).1.mpr (matches_delta ψ P₁ P₂ delta delta')

end HigherReconstruction.HHPrimitive.Rebase
