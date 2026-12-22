import D5OriginalGammaLocalizedRead
import D5OriginalGammaTwoChartProducts

/-! A two-chart degree-zero localization interface for the original End X.
Supply the actual two restrictions and their common overlap restriction.
The sheaf input is only the ordinary separatedness and original gluing
in degree zero, not higher Čech comparisons, tilting, or a matrix model. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Cech
open CategoryTheory
universe u v w

variable {R U V W U' V' W' : Type u} [CommRing R]
  (S : Submonoid R)
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [AddCommGroup U'] [Module R U'] [AddCommGroup V'] [Module R V'] [AddCommGroup W'] [Module R W']
  {C : Type v} [Category.{u} C] [Preadditive C] [Linear R C] {X : C}
  {C' : Type w} [Category.{u} C'] [Preadditive C'] [Linear R C'] {X' : C'}

private def nativeTwoChartDelta {A B E : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup E] [Module R E]
    (u : A →ₗ[R] E) (v : B →ₗ[R] E) : A × B →ₗ[R] E :=
  u.comp (LinearMap.fst R A B) - v.comp (LinearMap.snd R A B)

theorem originalGamma_localized_from_twoCharts {D : Type u}
    [CommRing D] [Algebra R D] [IsLocalization S D]
    [Module D (End X')] [IsScalarTower R D (End X')]
    (g : End X →ₐ[R] End X')
    (u : End X →ₗ[R] U) (v : End X →ₗ[R] V)
    (u' : End X' →ₗ[R] U') (v' : End X' →ₗ[R] V')
    (rU : U →ₗ[R] W) (rV : V →ₗ[R] W)
    (rU' : U' →ₗ[R] W') (rV' : V' →ₗ[R] W')
    (lU : U →ₗ[R] U') (lV : V →ₗ[R] V') (lW : W →ₗ[R] W')
    [IsLocalizedModule S lU] [IsLocalizedModule S lV] [IsLocalizedModule S lW]
    (separated : Function.Injective (fun a => (u a,v a)))
    (separated' : Function.Injective (fun a => (u' a,v' a)))
    (glue : ∀ y : U × V, rU y.1 = rV y.2 ↔ ∃ a, (u a,v a) = y)
    (agree' : ∀ a, rU' (u' a) = rV' (v' a))
    (readU : ∀ a, u' (g a) = lU (u a)) (readV : ∀ a, v' (g a) = lV (v a))
    (faceU : ∀ x, rU' (lU x) = lW (rU x)) (faceV : ∀ x, rV' (lV x) = lW (rV x)) :
    IsLocalizedModule S g.toLinearMap := by
  let l₀ := lU.prodMap lV
  letI : IsLocalizedModule S l₀ := localized_twoChart_prod S lU lV
  refine localized_of_exactRead (D:=D) S (u.prod v) (u'.prod v')
    (nativeTwoChartDelta rU rV) (nativeTwoChartDelta rU' rV') g.toLinearMap
    l₀ lW separated separated' ?_ ?_ ?_ ?_
  · intro y
    change rU y.1 - rV y.2 = 0 ↔ ∃ a, (u a,v a) = y
    rw [sub_eq_zero]
    exact glue y
  · intro a
    change rU' (u' a) - rV' (v' a) = 0
    exact sub_eq_zero.mpr (agree' a)
  · intro a
    change (u' (g a),v' (g a)) = (lU (u a),lV (v a))
    exact Prod.ext (readU a) (readV a)
  · intro y
    change rU' (lU y.1) - rV' (lV y.2) = lW (rU y.1 - rV y.2)
    rw [faceU,faceV,map_sub]

#print axioms originalGamma_localized_from_twoCharts
end HigherReconstruction.D5Contact.Formal.Geometry.Cech
end
