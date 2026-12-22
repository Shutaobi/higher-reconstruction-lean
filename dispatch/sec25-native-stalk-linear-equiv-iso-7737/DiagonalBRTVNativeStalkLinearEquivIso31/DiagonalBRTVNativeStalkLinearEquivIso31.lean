import HigherReconstruction.DiagonalBRTVStalkFreeBoundResolution31

/-! Put the specified linear isomorphism in degree zero between the
original coherent stalks. The inverse is the specified inverse, not
an isomorphism induced by an unrelated quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
open CategoryTheory SYStalk.StalkBounded
open DiagonalTower (Chain)
universe u
variable {R : Type u} [CommRing R]

private theorem nativeStalkLinearIso_chainExt31 {X Y : DiagonalTower.Cochain.{u,u} R}
    {f g : Chain X Y} (h : ∀ i x, f.app i x = g.app i x) : f = g := by
  have e : f.app = g.app := funext (fun i => LinearMap.ext (h i))
  cases f
  cases g
  cases e
  rfl

def actualNativeStalkLinearEquivIso31 {M N : Coh R} (e : M.M ≃ₗ[R] N.M) :
    object M ≅ object N where
  hom := SYStalk.StalkComplex.morphism (M:=M) (N:=N) e.toLinearMap
  inv := SYStalk.StalkComplex.morphism (M:=N) (N:=M) e.symm.toLinearMap
  hom_inv_id := by
    apply nativeStalkLinearIso_chainExt31
    intro i x
    by_cases hi : i = 0
    · subst i
      exact e.symm_apply_apply x
    · letI : Subsingleton ((object M).cochain.X i) := SYStalk.StalkComplex.nonzero_degree_trivial M i hi
      exact Subsingleton.elim _ _
  inv_hom_id := by
    apply nativeStalkLinearIso_chainExt31
    intro i x
    by_cases hi : i = 0
    · subst i
      exact e.apply_symm_apply x
    · letI : Subsingleton ((object N).cochain.X i) := SYStalk.StalkComplex.nonzero_degree_trivial N i hi
      exact Subsingleton.elim _ _

theorem actualNativeStalkLinearEquivIso_homZero31 {M N : Coh R} (e : M.M ≃ₗ[R] N.M) (x : M.M) :
    (show Chain (object M).cochain (object N).cochain from (actualNativeStalkLinearEquivIso31 e).hom).app 0 x =
      e x := rfl

#print axioms actualNativeStalkLinearEquivIso31
#print axioms actualNativeStalkLinearEquivIso_homZero31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.BoundedCoh
end
