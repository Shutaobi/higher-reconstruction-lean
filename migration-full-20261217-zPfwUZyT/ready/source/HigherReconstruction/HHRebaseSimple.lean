import HigherReconstruction.HHRebaseModel

/-!
# Transport of the labelled simple modules

The index of the Ext matrix on the second algebra is forced: for a
right R-module V, a scalar s in S acts by φ⁻¹(s). This is an honest
change of scalars and not an arbitrary reindexing of isomorphism classes.
-/
noncomputable section
namespace HigherReconstruction.HHPrimitive.Rebase
open HigherReconstruction.BarTriangular HigherReconstruction.BarCoderivation
  HigherReconstruction.BarVariation HigherReconstruction.BarMarked
  HigherReconstruction.BarBianchi HigherReconstruction.BarDesuspension
  HigherReconstruction.BarStageRestriction HigherReconstruction.BarNormalizedDefect
  HigherReconstruction.BarConcreteLifting HigherReconstruction.HHBarMap
  HigherReconstruction.HHArityCone MulOpposite
open scoped TensorProduct

universe u
variable {k R S Q A B J : Type u} [Field k] [Ring R] [Algebra k R]
  [Ring S] [Algebra k S] [Ring Q] [Algebra k Q] (φ : R ≃ₐ[k] S)
  {M : Model k A R} {N : Model k B S} {U : Model k J S}


section Restrict
variable (Z : Type u) [AddCommGroup Z] [Module S Z]

def restriction : Module R Z :=
  Module.compHom Z φ.toRingEquiv.toRingHom

def forget : letI := restriction φ Z
    Z →ₛₗ[φ.toRingEquiv.toRingHom] Z := by
  letI := restriction φ Z
  exact { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

theorem restrict_simple [IsSimpleModule S Z] : letI := restriction φ Z
    IsSimpleModule R Z := by
  letI := restriction φ Z
  letI : RingHomSurjective φ.toRingEquiv.toRingHom := ⟨φ.surjective⟩
  exact ((forget φ Z).isSimpleModule_iff_of_bijective Function.bijective_id).mpr inferInstance

theorem restrict_tower [Module k Z] [IsScalarTower k S Z] :
    letI := restriction φ Z
    IsScalarTower k R Z := by
  letI := restriction φ Z
  apply IsScalarTower.of_algebraMap_smul
  intro c x
  change φ (algebraMap k R c) • x = c • x
  rw [AlgEquiv.commutes, IsScalarTower.algebraMap_smul]
end Restrict

def simple (i : SimpleRight k R) : SimpleRight k S where
  carrier := i.carrier
  right := restriction (AlgEquiv.op φ.symm) i.carrier
  tower := restrict_tower (AlgEquiv.op φ.symm) i.carrier
  simple := restrict_simple (AlgEquiv.op φ.symm) i.carrier

theorem simple_smul (i : SimpleRight k R) (x : i.carrier) (s : S) :
    (rightAct k S (simple φ i).carrier).act s x = op (φ.symm s) • x := rfl

theorem simple_roundtrip (i : SimpleRight k R) (x : i.carrier) (r : R) :
    (rightAct k R (simple φ.symm (simple φ i)).carrier).act r x = op r • x := by
  change op (φ.symm (φ r)) • x = _
  rw [φ.symm_apply_apply]

def pair (i : Pair k R) : Pair k S := (simple φ i.1, simple φ i.2)

end HigherReconstruction.HHPrimitive.Rebase
