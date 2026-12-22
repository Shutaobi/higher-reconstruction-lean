import HigherReconstruction.HHBCKNativeLabels
import HigherReconstruction.HHBCKAbove

/-! Fixed lower isomorphism with distinct H⁰ rings. All cutoff and
matrix tests now quantify over the literal derived Hom spaces. -/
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
  (d : ℤ) (hd : 2 ≤ d)
  (coords : Function.Bijective M.zeroCoordinates)
  (coords' : Function.Bijective N.zeroCoordinates)
  (fg : ∀ i : ℤ, i < 0 → Module.Finite R
    ((HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords).Graded i))
  (fg' : ∀ i : ℤ, i < 0 → Module.Finite S
    ((HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords').Graded i))
  (above : Intrinsic.LocalizedAbove P₁ d) (above' : Intrinsic.LocalizedAbove P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))

include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem native_rebased
    (a : Arrow (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    let h : 1-d ≤ -1 := by omega
    let ψ := stagePhi m n h a coords coords' iso
    (Extension ψ m n h a ↔ NativeMatches ψ P₁ P₂ d) ∧
    (NativeMatches ψ P₁ P₂ d ↔ heads ψ h₁ h₂ (1-d)) ∧
    (heads ψ h₁ h₂ (1-d) ↔ Extension ψ m n h a) ∧
    (layers ψ h₁ h₂ (1-d) ↔ Extension ψ m n h a) := by
  intro h₁ h₂ h ψ
  have cmp := nativeMatches_iff ψ P₁ P₂ d
  obtain ⟨e,g,i,j⟩ := postnikov t s qi qi' m n d hd coords coords' fg fg'
    ((Intrinsic.localizedAbove_iff P₁ d).mp above) ((Intrinsic.localizedAbove_iff P₂ d).mp above')
    roots Z residue a z iso
  exact ⟨e.trans cmp.symm,cmp.trans g,i,j⟩


#print axioms native_rebased
end HigherReconstruction.HHPrimitive.Rebase
