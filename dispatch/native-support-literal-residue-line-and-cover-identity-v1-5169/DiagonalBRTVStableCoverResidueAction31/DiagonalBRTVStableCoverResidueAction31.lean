import HigherReconstruction.HHPeriodTakahashi

/-! For an actual fixed finite free cover, if the maximal ideal kills
its stable identity, the scalar identity map factors through the
literal residue algebra. Precompose with evaluation at one on
End_R(R/m). This constructs the required action, not merely a
nonfree-locus statement. Nonvanishing remains a separate assertion. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
universe u
variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]
  [IsLocalRing R] (c : HigherReconstruction.Periodic.Support.Cover R M)
local notation "m" => IsLocalRing.maximalIdeal R

private def coverIdentityScalarLine31 : R →ₗ[R] c.stable where
  toFun a := a • c.identity
  map_add' a b := add_smul a b c.identity
  map_smul' a b := mul_smul a b c.identity

private def residueEndEvaluateOne31 (R : Type u) [CommRing R] [IsLocalRing R] :
    Module.End R (R ⧸ IsLocalRing.maximalIdeal R) →ₗ[R] (R ⧸ IsLocalRing.maximalIdeal R) where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def stableCoverResidueAction31 (h : ∀ r ∈ m, r • c.identity = 0) :
    Module.End R (R ⧸ m) →ₗ[R] c.stable :=
  (((m : Submodule R R).liftQ (coverIdentityScalarLine31 c)) (fun r hr => h r hr)).comp
    (residueEndEvaluateOne31 R)

theorem stableCoverResidueAction_unit31 (h : ∀ r ∈ m, r • c.identity = 0) :
    stableCoverResidueAction31 c h LinearMap.id = c.identity := by
  change (1 : R) • c.identity = c.identity
  exact one_smul R c.identity

#print axioms stableCoverResidueAction31
#print axioms stableCoverResidueAction_unit31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV
end
