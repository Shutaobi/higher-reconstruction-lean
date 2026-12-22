import HigherReconstruction.HHBarStageUnary
import HigherReconstruction.HHRebasePostnikov

/-!
# §4: strict-stage comparison implies determination for the prescribed arrow

The strict map F is given only at P_{d−2}. The forward A∞ array a is
also fixed in advance. Agreement on unary classes is the concrete
interface to the minimal-model comparison theorem. Neither the
inverse nor bijectivity of a₁ nor its coefficient isomorphism is
assumed. We deduce them from this interface and the stage dg map.

The output uses the original a, not a substituted isomorphism; its
extension square is equality of the literal bar projections. The
general A∞ statement without a strict stage arrow remains the separate
theorem Rebase.determination.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open HigherReconstruction.HHBarMap.DGSide
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q]
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


theorem dgCutoff (d : ℤ) (hd : 2 ≤ d) : 2-d ≤ 0 := by omega
theorem suspendedCutoff (d : ℤ) (hd : 2 ≤ d) : 1-d ≤ -1 := by omega

def inputWindow (M : Model k A R) (m : ∀ a, M.m [a] = 0) (d : ℤ) (hd : 2 ≤ d) :
    Window M (Cut.model M m (suspendedCutoff d hd)) (2-d-1) := by
  rw [show 2-d-1 = 1-d by omega]
  exact Cut.window M m (suspendedCutoff d hd)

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



set_option maxHeartbeats 1500000 in
include qi in
theorem input_model (P₁ : DGSide U₁ Q₁) :
    P₁.IsTruncationModel (dgCutoff d hd) (Cut.model M m (suspendedCutoff d hd))
      (P₁.windowTaylor t (inputWindow M m d hd))
      (P₁.windowUnary t (inputWindow M m d hd)) := by
  apply P₁.window_model t _ (dgCutoff d hd) _ (Cut.minUnary m) qi
  intro i
  rw [show 2-d-1 = 1-d by omega]
  exact i.property

variable (F : StrictDG (P₁.truncW (2-d)) (P₁.truncD (2-d))
    (P₂.truncW (2-d)) (P₂.truncD (2-d)))
  (hf : F.QuasiIso)

def strictLabel : R ≃ₐ[k] S :=
  F.stagePhi (dgCutoff d hd) (dgCutoff d hd)
    (presented_full t (Cut.minUnary m) qi coords P₁)
    (presented_full s (Cut.minUnary n) qi' coords' P₂) (hf 0)

set_option maxHeartbeats 1650000 in
include qi qi' m n coords coords' fg fg' roots hI residue hd above above' hf in
theorem determination_strict
    (a : Arrow (Cut.model M m (suspendedCutoff d hd)) (Cut.model N n (suspendedCutoff d hd)))
    (z : a.f [] = 0)
    (agree : AgreesUnary F (P₁.windowUnary t (inputWindow M m d hd))
        (P₂.windowUnary s (inputWindow N n d hd)) a.f) :
    let φ := strictLabel t s qi qi' m n coords coords' d hd F hf
    let h₁ := HHSemi.presents_minimal P₁ t (Cut.minUnary m) qi coords
    let h₂ := HHSemi.presents_minimal P₂ s (Cut.minUnary n) qi' coords'
    let h := suspendedCutoff d hd
    Function.Bijective (unary a.f) ∧
    Realizes φ (Cut.model M m h) (Cut.model N n h) a.f ∧
    (Extension φ m n h a ↔ matrices φ L₁ L₂ d) ∧
    (matrices φ L₁ L₂ d ↔ heads φ h₁ h₂ (1-d)) ∧
    (heads φ h₁ h₂ (1-d) ↔ Extension φ m n h a) ∧
    (layers φ h₁ h₂ (1-d) ↔ Extension φ m n h a) := by
  intro φ h₁ h₂ h
  have first := input_model t qi m d hd P₁
  have second := input_model s qi' n d hd P₂
  obtain ⟨iso,hp⟩ := strict_unary_comparison (dgCutoff d hd) F hf
    (presented_full t (Cut.minUnary m) qi coords P₁)
    (presented_full s (Cut.minUnary n) qi' coords' P₂) first second a.f agree
  refine ⟨iso,hp,?_⟩
  exact determination φ L₁ L₂ t s qi qi' m n coords coords' fg fg' roots I hI residue
    d hd above above' a z iso hp

#print axioms input_model
#print axioms strictLabel
#print axioms determination_strict
end HigherReconstruction.HHPrimitive.Rebase

