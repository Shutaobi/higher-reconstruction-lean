import HigherReconstruction.HHResolvedOpposite
import HigherReconstruction.HHSemiConclusion

/-!
# §4 after (4.2), using arbitrary K-projective resolutions on both sides

Only the standard realization of a chosen K-projective resolution as a
derived Hom is external. It need not be the bar resolution. The right
answer is the actual cohomology of Hom from any resolution of S. The
normalized bar comparison, change of resolutions, signed transposition,
and finite-generation induction are internal proofs.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap HHArityCone HHArityCone.Opposite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u
variable {k R A B Λ S T : Type u} {C Z : Type*} [Field k] [Ring R] [Algebra k R]
  [Category C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)]
  [HasZeroObject C] [Pretriangulated C] [Linear k C] [IsTriangulated C]
  [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)
  [CommRing Z] [IsLocalRing Z] [IsNoetherianRing Z] [Algebra k Z] [Algebra Z R]
  [IsScalarTower k Z R] [Module.Finite Z R]
  (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  [Ring Λ] [Algebra k Λ] {M : Model k A R} {N : Model k B R} {L : DGSide N Λ}
  [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] [IsSimpleModule Rᵐᵒᵖ T]
  (D : DualHeart ρ (rightAct k R S)) (E : DualHeart ρ (rightAct k R T))
  (hq : coherent ρ Q) (bq : bounded ρ Q 0)
  {t : Triangulated.TStructure C} (std : Standard ρ t)
  (X : Resolution L (rightAct k R S))
  (Y : Resolution (oppositeSide L) (dualAct (rightAct k R T))) (p : ℤ)
  (derived : ResolvedH Y (dualAct (rightAct k R S)) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧))
include res hq bq std derived

theorem finite_simple_ext : Module.Finite k (ResolvedH X (rightAct k R T) p) := by
  letI := IsNoetherianRing.of_finite Z R
  letI := local_right_finite k Z R S res
  letI := local_right_finite k Z R T res
  haveI := finite_dual_hom ρ _ _ D E hq bq (orthogonal ρ std) p
  exact Module.Finite.equiv ((resolvedOpposite X Y p).trans derived).symm

theorem finite_simple_hh (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap))) :
    Module.Finite k (HH M (homActions (rightAct k R S) (rightAct k R T)) p) :=
  simple_pair_hh ρ res L D E hq bq std p
    ((normalToResolved Y (dualAct (rightAct k R S)) p).trans derived) a hm qi

end
end HigherReconstruction.HHSemi
