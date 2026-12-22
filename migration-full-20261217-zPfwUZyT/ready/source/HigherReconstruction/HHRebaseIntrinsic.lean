import HigherReconstruction.HHRebaseAll
import HigherReconstruction.HHRebaseStage
import HigherReconstruction.HHRebasePostnikov

/-!
# §4, finite Postnikov determination with φ = H⁰(f)

The theorem uses only one raw forward map on the retained-letter cut,
with a bijective unary coefficient. In particular, no choice of φ, no
inverse array, no finite list of representatives, and no resolution
family is part of the input. The two H⁰ rings need not be the same;
the right-hand dg algebra need not be an algebra over the given centre.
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

set_option maxHeartbeats 1600000 in
include qi qi' m n d hd coords coords' fg fg' roots above above' residue in
theorem postnikov
    (a : Arrow (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f)) :
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    let h : 1-d ≤ -1 := by omega
    let ψ := stagePhi m n h a coords coords' iso
    (Extension ψ m n h a ↔ Matches ψ P₁ P₂ d) ∧
    (Matches ψ P₁ P₂ d ↔ heads ψ h₁ h₂ (1-d)) ∧
    (heads ψ h₁ h₂ (1-d) ↔ Extension ψ m n h a) ∧
    (layers ψ h₁ h₂ (1-d) ↔ Extension ψ m n h a) := by
  intro h₁ h₂ h ψ
  let I := IsLocalRing.maximalIdeal Z
  have hI : I ≤ Ideal.jacobson ⊥ := IsLocalRing.maximalIdeal_le_jacobson ⊥
  let L₁ := Intrinsic.canonical P₁
  let L₂ := Intrinsic.canonical P₂
  have eq := matches_iff ψ L₁ L₂ I hI residue (d:=d)
  obtain ⟨ex,hdim,hhead,hlayer⟩ := determination ψ L₁ L₂ t s qi qi' m n coords coords'
    fg fg' roots I hI residue d hd (Intrinsic.to_bound L₁ above) (Intrinsic.to_bound L₂ above')
    a z iso (stagePhi_realizes m n h coords coords' a iso)
  exact ⟨ex.trans eq.symm,eq.trans hdim,hhead,hlayer⟩

end HigherReconstruction.HHPrimitive.Rebase
