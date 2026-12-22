import HigherReconstruction.HHSemiSimple
import HigherReconstruction.HHSemiNormal

/-!
# §4, finiteness for simple pairs under the manuscript's base conditions

Z denotes the central local ring, R = H⁰ of the dg algebra, Λ is the
underlying dg algebra in bar coordinates, and Q is its free rank-one
object of the derived category of left Λ-modules. Neither noetherianity
of R nor finite dimension of either simple is a hypothesis here.
Completeness and algebraic closedness are not needed for this step.
-/
namespace HigherReconstruction.HHSemi
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Preadditive Category
noncomputable section
variable {R C : Type*} [Ring R] [Category C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, Functor.Additive (shiftFunctor C n)] {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)

open HHBarMap HHArityCone HHArityCone.Opposite
variable [HasZeroObject C] [Pretriangulated C]

variable {k Z S T Λ A B : Type*} [Field k] [CommRing Z] [IsLocalRing Z]
  [IsNoetherianRing Z] [Algebra k Z] [Algebra k R] [Algebra Z R]
  [IsScalarTower k Z R] [Module.Finite Z R]
  (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  [Ring Λ] [Algebra k Λ] {M : Model k A R} {N : Model k B R} (L : DGSide N Λ)
  [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] [IsSimpleModule Rᵐᵒᵖ T]
  [Linear k C] [IsTriangulated C] [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)]
  (D : DualHeart ρ (rightAct k R S)) (E : DualHeart ρ (rightAct k R T))
  (hq : coherent ρ Q) (bq : bounded ρ Q 0)
  {t : Triangulated.TStructure C} (std : Standard ρ t)
  (p : ℤ)
  (left : NormalH (oppositeSide L) (dualAct (rightAct k R T)) (dualAct (rightAct k R S)) p
    ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧))
include res hq bq std left

theorem simple_right_normal :
    Module.Finite k (NormalH L (rightAct k R S) (rightAct k R T) p) := by
  letI := IsNoetherianRing.of_finite Z R
  letI := local_right_finite k Z R S res
  letI := local_right_finite k Z R T res
  exact finite_normal ρ L _ _ D E hq bq std p left

theorem simple_right_ext {V : Type*} [AddCommGroup V] [Module k V]
    (right : NormalH L (rightAct k R S) (rightAct k R T) p ≃ₗ[k] V) :
    Module.Finite k V := by
  haveI := simple_right_normal ρ res L D E hq bq std p left
  exact Module.Finite.equiv right

theorem simple_pair_hh (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap))) :
    Module.Finite k (HH M (homActions (rightAct k R S) (rightAct k R T)) p) := by
  haveI := simple_right_normal ρ res L D E hq bq std p left
  exact Module.Finite.equiv (eq42LinearNormal L (rightAct k R S) (rightAct k R T) a hm qi p).symm

end
end HigherReconstruction.HHSemi
