import HigherReconstruction.PeifferCYDelta
import HigherReconstruction.PeifferOrdCombine

/-! # The single ordinary third-syzygy hypothesis gives both §5 bounds
Ext means normalized bar cohomology, not a separate Ext universe. -/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR.Ord
open HHPrimitive COS HHBarMap MulOpposite
open BarTriangular BarDesuspension BarCoderivation
universe u
variable {k Λ I X Y : Type u} [Field k] [Ring Λ] [Algebra k Λ]
  {M : Model k I Λ} {P : DGSide M Λ}
  [AddCommGroup X] [Module k X] [Module Λᵐᵒᵖ X] [IsScalarTower k Λᵐᵒᵖ X]
  [AddCommGroup Y] [Module k Y]

open HHArityCone
open FiniteQuotient (Syzygy ThirdProjective ThreeBound)

theorem cochains_zero (W : RightAct k Λ Y) (D : Resolution P (rightAct k Λ X))
    {n : ℕ} (d : Bounded D n) {p : ℤ} (hp : (n:ℤ) < p) :
    Subsingleton (resolvedCochains D W p) := by
  constructor
  intro f g
  apply Subtype.ext
  apply D.ext_grade
  intro j z hz
  by_cases e : j = -p
  · rw [d j (by omega) z hz,map_zero,map_zero]
  · rw [f.property.2 j e z hz,g.property.2 j e z hz]

theorem vanishing (h : Shape P) (W : RightAct k Λ Y)
    {n : ℕ} (s : Syzygy Λᵐᵒᵖ n X) {p : ℤ} (hp : (n:ℤ) < p) :
    Subsingleton (NormalH P (rightAct k Λ X) W p) := by
  obtain ⟨D,d⟩ := realize h n s
  haveI : Subsingleton ((linearResolved D W).V (p-1+1)) :=
    cochains_zero W D d (by omega)
  haveI : Subsingleton (ResolvedH D W p) := by
    unfold ResolvedH LinearSystem.H
    exact (Submodule.mkQ_surjective _).subsingleton
  exact (normalToResolved D W p).injective.subsingleton

theorem bar_bound (k : Type u) [Field k] (Λ : Type u) [Ring Λ] [Algebra k Λ]
    [Nontrivial Λ] (g : ThirdProjective Λᵐᵒᵖ) : GlobalBound k Λ := by
  intro X Y _ _ _ _ _ _ _ _ p hp
  exact vanishing (shape k Λ) (rightAct k Λ Y) (g X) (by omega)

theorem both (k T Λ : Type u) [Field k] [CommRing T] [Ring Λ] [Nontrivial Λ]
    [Algebra k Λ] [Algebra T Λ] [IsNoetherianRing T] [Module.Finite T Λ]
    (g : ThirdProjective Λᵐᵒᵖ) : GlobalBound k Λ ∧ ThreeBound T Λᵐᵒᵖ :=
  ⟨bar_bound k Λ g, ThirdProjective.finite Λᵐᵒᵖ T g⟩

#print axioms vanishing
#print axioms bar_bound
#print axioms both
end HigherReconstruction.PeifferBar.NCCR.Ord

