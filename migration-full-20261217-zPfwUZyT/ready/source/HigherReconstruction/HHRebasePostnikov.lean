import HigherReconstruction.HHRebaseArrow
import HigherReconstruction.HHRebaseComparisons

/-!
# Finite Postnikov determination over two distinct H⁰ rings

Use the literal quotient by both radical actions over the second ring
before restriction. The same φ acts in the matrix, layer and head
comparisons, and it is the action of the input forward array.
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
  (L₁ : Resolutions P₁) (L₂ : Resolutions P₂)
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
  (roots : Block.RootCondition k)
  {Z : Type u} [CommRing Z] [Algebra k Z] [Algebra Z R] [IsScalarTower k Z R]
  [IsNoetherianRing Z] [Module.Finite Z R] (I : Ideal Z)
  [IsAdicComplete I Z] (hI : I ≤ Ideal.jacobson ⊥)
  (residue : Function.Surjective (algebraMap k (Z ⧸ I)))

variable (d : ℤ) (hd : 2 ≤ d)
  (above : ∀ i j, d < j → Subsingleton (pairExt L₁ i j))
  (above' : ∀ i j, d < j → Subsingleton (pairExt L₂ i j))

set_option maxHeartbeats 1350000 in
include qi qi' m n coords coords' fg fg' roots hI residue hd above above' in
theorem determination
    (a : Arrow (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega)))
    (z : a.f [] = 0) (iso : Function.Bijective (unary a.f))
    (hp : Realizes φ (Cut.model M m (show 1-d ≤ -1 by omega))
      (Cut.model N n (show 1-d ≤ -1 by omega)) a.f) :
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    let h : 1-d ≤ -1 := by omega
    (Extension φ m n h a ↔ matrices φ L₁ L₂ d) ∧
    (matrices φ L₁ L₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
    (heads φ h₁ h₂ (1-d) ↔ Extension φ m n h a) ∧
    (layers φ h₁ h₂ (1-d) ↔ Extension φ m n h a) := by
  intro h₁ h₂ h
  let p := HHSemi.presents_minimal (dg φ P₂) (transition φ s)
    (Cut.minUnary (M:=model φ N) n) (quasi φ s qi') (coordinates φ coords')
  have g : ∀ i : ℤ, i < 0 → Module.Finite R (p.Graded i) :=
    fun i hi => finite φ h₂ p i (fg' i hi)
  have E := extension_iff φ m n h a hp
  have D := matrix_iff φ L₁ L₂ d
  have H := heads_iff φ h₁ h₂ p (1-d)
  have B := layers_iff φ h₁ h₂ p (1-d)
  obtain ⟨ed,dh,he,be⟩ := Cut.determination L₁ (resolutions φ L₂) t (transition φ s) qi
    (quasi φ s qi') m n d hd coords (coordinates φ coords') fg g above
    (extBound φ L₂ d above') roots I hI residue (a.common φ hp) z iso
  exact ⟨E.trans (ed.trans D), D.symm.trans (dh.trans H),
    H.symm.trans (he.trans E.symm), B.symm.trans (be.trans E.symm)⟩

end HigherReconstruction.HHPrimitive.Rebase
