import HigherReconstruction.HHCOSSpan

/-!
# §4 determination and the §5 forward implication at the dg level

The first result consumes a single truncation isomorphism, not a
sequence of arbitrarily chosen extensions. The second is the actual
three-dimensional specialization: its only numerical input at the
critical degree is the Kronecker formula on each side.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.COS
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct
open DGSide Rebase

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
  (above : Intrinsic.Above P₁ d) (above' : Intrinsic.Above P₂ d)
  (roots : Block.RootCondition k)
  (Z : Type u) [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] [IsLocalRing Z]
  [IsAdicComplete (IsLocalRing.maximalIdeal Z) Z]
  (residue : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))

set_option maxHeartbeats 1500000 in
include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem determined (cos : HasEnvelope M m)
    (a : Arrow (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let h : 1-d ≤ -1 := by omega
    let ψ := stagePhi m n h a coords coords' iso
    (Matches ψ P₁ P₂ d ∨
      heads ψ (HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords)
        (HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords') (1-d) ∨
      layers ψ (HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords)
        (HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords') (1-d)) →
    Extension ψ m n h a ∧ Nonempty (Span ψ P₁ P₂) := by
  intro h ψ test
  obtain ⟨e,_,j,l⟩ := postnikov t s qi qi' m n d hd coords coords' fg fg' above above'
    roots Z residue a z iso
  have ext : Extension ψ m n h a := test.elim e.mpr (fun v => v.elim j.mp l.mp)
  refine ⟨ext,?_⟩
  obtain ⟨F,_⟩ := ext
  exact strictify t s qi qi' m n coords coords' cos F

section Three
variable (above₃ : Intrinsic.Above P₁ 3) (above₃' : Intrinsic.Above P₂ 3)

set_option maxHeartbeats 1500000 in
include qi qi' m n coords coords' fg fg' roots above₃ above₃' residue in
theorem determined_three (cos : HasEnvelope M m)
    (delta : TopDelta P₁ 3) (delta' : TopDelta P₂ 3)
    (a : Arrow (Cut.model M m (show -2 ≤ (-1:ℤ) by decide))
      (Cut.model N n (show -2 ≤ (-1:ℤ) by decide)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let h : -2 ≤ (-1:ℤ) := by decide
    let ψ := stagePhi m n h a coords coords' iso
    Extension ψ m n h a ∧ Nonempty (Span ψ P₁ P₂) := by
  intro h ψ
  exact determined t s qi qi' m n 3 (by decide) coords coords' fg fg' above₃ above₃'
    roots Z residue cos a z iso (.inl (matches_delta ψ P₁ P₂ delta delta'))


set_option maxHeartbeats 900000 in
include qi qi' m n coords coords' fg fg' roots above₃ above₃' residue in
theorem fixed_three (cos : HasEnvelope M m)
    (delta : TopDelta P₁ 3) (delta' : TopDelta P₂ 3)
    (a : Arrow (Cut.model M m (show -2 ≤ (-1:ℤ) by decide))
      (Cut.model N n (show -2 ≤ (-1:ℤ) by decide)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f))
    (given : Realizes φ (Cut.model M m (show -2 ≤ (-1:ℤ) by decide))
      (Cut.model N n (show -2 ≤ (-1:ℤ) by decide)) a.f) :
    Extension φ m n (show -2 ≤ (-1:ℤ) by decide) a ∧ Nonempty (Span φ P₁ P₂) := by
  let h : -2 ≤ (-1:ℤ) := by decide
  have e := stagePhi_unique φ m n h coords coords' a iso given
  rw [← e]
  exact determined_three t s qi qi' m n coords coords' fg fg' roots Z residue
    above₃ above₃' cos delta delta' a z iso

end Three

end HigherReconstruction.HHPrimitive.COS
