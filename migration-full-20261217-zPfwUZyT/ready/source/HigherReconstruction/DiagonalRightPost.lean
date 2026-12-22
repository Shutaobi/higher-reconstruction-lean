import HigherReconstruction.DiagonalRightProbe

/-!
# Postcomposition by closed degree-zero maps gives natural transformations
-/
namespace HigherReconstruction.DiagonalRight
noncomputable section
open DiagonalCurved DiagonalWeights FormalDiagonalHessian
universe u
variable {A : Type u} [CommRing A] {p : Periodic A}
    {N P : Type u} [AddCommGroup N] [Module (Periodic A) N] [Module A N]
    [IsScalarTower A (Periodic A) N] [AddCommGroup P] [Module (Periodic A) P] [Module A P]
    [IsScalarTower A (Periodic A) P]
    (V : Object A (Periodic A) N p) (W : Object A (Periodic A) P p)
    (e : N →ₗ[Periodic A] P)
    (h : ∀ n x, x ∈ V.part n → e x ∈ W.part n)
    (hd : ∀ x, W.D (e x) = e (V.D x))

def postMap : Natural (rep V) (rep W) where
  atObj U := {
    app n := {
      toFun f := ⟨e.comp f.val,fun m x hx => h (m+n) _ (f.property m x hx)⟩
      map_add' f g := Subtype.ext (LinearMap.ext fun x => map_add e (f.val x) (g.val x))
      map_smul' c f := by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change e (c • f.val x) = c • e (f.val x)
        rw [← IsScalarTower.algebraMap_smul (Periodic A) c,map_smul,IsScalarTower.algebraMap_smul] }
    comm n f := by
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      change ((hom U.obj W).d n ⟨e.comp f.val,
        fun m y hy => h (m+n) _ (f.property m y hy)⟩).val x =
        e (((hom U.obj V).d n f).val x)
      rw [hom_apply,hom_apply,LinearMap.comp_apply,LinearMap.comp_apply,hd,map_sub,twist_map] }
  natural _ _ _ _ _ _ := rfl

#print axioms postMap
end
end HigherReconstruction.DiagonalRight
