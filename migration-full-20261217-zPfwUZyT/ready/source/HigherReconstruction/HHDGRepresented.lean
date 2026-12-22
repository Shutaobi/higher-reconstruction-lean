import HigherReconstruction.HHDGCoordinates
import HigherReconstruction.HHSemiResolved

/-!
# §4 finite Ext with the manuscript's dg finiteness condition

There are two standard derived-category identifications at this boundary.
The rank-one free object represents cohomology of Λ, compatibly with its
left R=H⁰(Λ)-action. A K-projective resolution computes derived Hom. The
dg input for finite generation is now exactly finite generation of the
negative-degree cohomology modules just constructed from Λ. Degree zero
and the positive-degree cutoff are proved, not supplied as hypotheses.
-/
namespace HigherReconstruction.HHSemi
open HHBarMap HHArityCone HHArityCone.Opposite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
noncomputable section
universe u
variable {k R A B Λ S T : Type u} {C Z : Type*} [Field k] [Ring R] [Algebra k R]
  [Category C] [Preadditive C] [HasShift C ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C n)]

  {Q : C} (ρ : R →+* (End Q)ᵐᵒᵖ)
  [Ring Λ] [Algebra k Λ] {M : Model k A R} {N : Model k B R} {L : DGSide N Λ}
  (q : Presents L)
  (free : ∀ i : ℤ, H ρ i Q ≃ₗ[R] q.Graded i)
  (neg : ∀ i : ℤ, i < 0 → Module.Finite R (q.Graded i))

include free neg in
theorem coherent_free : coherent ρ Q := by
  intro i
  haveI : Module.Finite R (q.Graded i) :=
    (lt_or_ge i 0).elim (neg i) (q.finite_nonnegative i)
  exact Module.Finite.equiv (free i).symm

include free in
theorem bounded_free : bounded ρ Q 0 := by
  intro i hi
  have h := cohom_nonpositive L hi
  exact ⟨fun _ _ => (free i).injective (h.elim _ _)⟩

variable [HasZeroObject C] [Pretriangulated C] [Linear k C] [IsTriangulated C]
  [∀ n : ℤ, Functor.Linear k (shiftFunctor C n)]
  [CommRing Z] [IsLocalRing Z] [IsNoetherianRing Z] [Algebra k Z] [Algebra Z R]
  [IsScalarTower k Z R] [Module.Finite Z R]
  (res : Function.Surjective (algebraMap k (Z ⧸ IsLocalRing.maximalIdeal Z)))
  [AddCommGroup S] [Module k S] [Module Rᵐᵒᵖ S] [IsScalarTower k Rᵐᵒᵖ S] [IsSimpleModule Rᵐᵒᵖ S]
  [AddCommGroup T] [Module k T] [Module Rᵐᵒᵖ T] [IsScalarTower k Rᵐᵒᵖ T] [IsSimpleModule Rᵐᵒᵖ T]
  (D : DualHeart ρ (rightAct k R S)) (E : DualHeart ρ (rightAct k R T))
  {t : Triangulated.TStructure C} (std : Standard ρ t)
  (X : Resolution L (rightAct k R S))
  (Y : Resolution (oppositeSide L) (dualAct (rightAct k R T))) (p : ℤ)
  (derived : ResolvedH Y (dualAct (rightAct k R S)) p ≃ₗ[k] (E.obj ⟶ D.obj⟦p⟧))

include res free neg std derived

theorem dg_simple_ext : Module.Finite k (ResolvedH X (rightAct k R T) p) :=
  finite_simple_ext ρ res D E (coherent_free ρ q free neg) (bounded_free ρ q free)
    std X Y p derived

theorem dg_simple_hh (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap))) :
    Module.Finite k (HH M (homActions (rightAct k R S) (rightAct k R T)) p) :=
  finite_simple_hh ρ res D E (coherent_free ρ q free neg) (bounded_free ρ q free)
    std Y p derived a hm qi

omit free neg in
theorem minimal_simple_hh (a : Transition M N) (hm : M.d₁ = 0)
    (qi : Function.Bijective (Unary.onH (M.d₁_unary N a.amap)))
    (coordinates : Function.Bijective M.zeroCoordinates)
    (reg : ∀ i : ℤ, H ρ i Q ≃ₗ[R] (presents_minimal L a hm qi coordinates).Graded i)
    (fg : ∀ i : ℤ, i < 0 → Module.Finite R ((presents_minimal L a hm qi coordinates).Graded i)) :
    Module.Finite k (HH M (homActions (rightAct k R S) (rightAct k R T)) p) :=
  dg_simple_hh ρ (presents_minimal L a hm qi coordinates) reg fg res D E std Y p derived a hm qi

end
end HigherReconstruction.HHSemi
