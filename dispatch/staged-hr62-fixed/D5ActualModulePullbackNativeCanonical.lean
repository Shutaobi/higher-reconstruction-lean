import D5ActualModulePullbackNativeUnit

/-! The adjunction isomorphism is exactly postcomposition with the
native section unit, rather than an unrelated bijection of hom sets. -/
noncomputable section
namespace HigherReconstruction.D5ActualAffine
open AlgebraicGeometry CategoryTheory Opposite
universe u
variable {X Y : Scheme.{u}}

theorem nativeActualModulePullbackUnitOfHom_comp (g : Y ⟶ X) (T : X.Modules)
    {M N : Y.Modules} (h : T ⟶ (nativeActualMathlibModulePushforward g).obj M)
    (f : M ⟶ N) :
    (nativeActualModulePullbackUnitOfHom g T M h).postcompose f =
      nativeActualModulePullbackUnitOfHom g T N
        (h ≫ (nativeActualMathlibModulePushforward g).map f) := by
  apply NativeActualRelativeSectionUnit.eq_of_nat
  ext W x
  rfl

theorem nativeActualMathlibModulePullbackUnit_isCanonical (g : Y ⟶ X) (T : X.Modules) :
    (nativeActualMathlibModulePullbackUnit g T).IsCanonicalPullbackUnit := by
  intro M
  let adj := nativeActualMathlibModulePullbackAdjunction g
  let e := (adj.homEquiv T M).trans (nativeActualModulePullbackUnitHomEquiv g T M)
  have h : (fun f : (nativeActualMathlibModulePullback g).obj T ⟶ M =>
      (nativeActualMathlibModulePullbackUnit g T).postcompose f) = e.toFun := by
    funext f
    change (nativeActualMathlibModulePullbackUnit g T).postcompose f =
      nativeActualModulePullbackUnitOfHom g T M (adj.homEquiv T M f)
    rw [Adjunction.homEquiv_unit]
    exact nativeActualModulePullbackUnitOfHom_comp g T (adj.unit.app T) f
  rw [h]
  exact e.bijective

#print axioms nativeActualModulePullbackUnitOfHom_comp
#print axioms nativeActualMathlibModulePullbackUnit_isCanonical
end HigherReconstruction.D5ActualAffine
end
