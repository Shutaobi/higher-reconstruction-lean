import HigherReconstruction.KEColumn
import HigherReconstruction.PeifferNodeSurface

/-! The regular coefficient on the literal right e-column of the completed
node. The ambient right-module operation is left multiplication by a,
not right multiplication by a or opposite coefficient multiplication.
No enhancement or localization is used in this leaf. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

open FiniteQuotient.Standard PeifferBar.Adjoined MulOpposite
universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothLambda31 :=
  Module.End (ground k).R ((ground k).R × (ground k).G)

abbrev ActualNodeBoothColumn31 :=
  FreeComponent.Column (ground k).R (ground k).G

def actualNodeBoothRegularLeft31 (a : ActualNodeBoothLambda31 k) :
    (ActualNodeBoothLambda31 k)ᵐᵒᵖ →ₗ[(ActualNodeBoothLambda31 k)ᵐᵒᵖ]
      (ActualNodeBoothLambda31 k)ᵐᵒᵖ where
  toFun z := z * op a
  map_add' x y := add_mul x y _
  map_smul' r z := mul_assoc r z (op a)

def actualNodeBoothCutRegular31 (a : ActualNodeBoothLambda31 k) :
    Module.End (ground k).R (ActualNodeBoothColumn31 k) :=
  (C (ground k).R (ground k).G).cutMap (actualNodeBoothRegularLeft31 k a)

abbrev actualNodeBoothColumnEval31 :
    ActualNodeBoothColumn31 k ≃ₗ[(ground k).R] ((ground k).R × (ground k).G) :=
  FreeComponent.evaluation (ground k).R (ground k).G

theorem actualNodeBoothCutRegular_eval31 (a : ActualNodeBoothLambda31 k)
    (x : ActualNodeBoothColumn31 k) :
    actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k a x) =
      a (actualNodeBoothColumnEval31 k x) := rfl

def actualNodeBoothFreeIncl31 :
    (ground k).R →ₗ[(ground k).R] ActualNodeBoothColumn31 k :=
  (actualNodeBoothColumnEval31 k).symm.toLinearMap.comp
    (LinearMap.inl (ground k).R (ground k).R (ground k).G)

def actualNodeBoothFreeProj31 :
    ActualNodeBoothColumn31 k →ₗ[(ground k).R] (ground k).R :=
  (LinearMap.fst (ground k).R (ground k).R (ground k).G).comp
    (actualNodeBoothColumnEval31 k).toLinearMap

theorem actualNodeBoothFreeProjIncl31 :
    (actualNodeBoothFreeProj31 k).comp (actualNodeBoothFreeIncl31 k) =
      (LinearMap.id : (ground k).R →ₗ[(ground k).R] (ground k).R) := by
  apply LinearMap.ext
  intro r
  change (actualNodeBoothColumnEval31 k
    ((actualNodeBoothColumnEval31 k).symm (r, 0))).1 = r
  rw [LinearEquiv.apply_symm_apply]

theorem actualNodeBoothCutRegular_dataE31 :
    actualNodeBoothCutRegular31 k ((C (ground k).R (ground k).G).data k).e =
      (actualNodeBoothFreeIncl31 k).comp (actualNodeBoothFreeProj31 k) := by
  apply LinearMap.ext
  intro x
  apply (actualNodeBoothColumnEval31 k).injective
  rw [actualNodeBoothCutRegular_eval31]
  change ((actualNodeBoothColumnEval31 k x).1, (0 : (ground k).G)) =
    actualNodeBoothColumnEval31 k
      ((actualNodeBoothColumnEval31 k).symm ((actualNodeBoothColumnEval31 k x).1, 0))
  exact ((actualNodeBoothColumnEval31 k).apply_symm_apply _).symm

#print axioms actualNodeBoothRegularLeft31
#print axioms actualNodeBoothCutRegular_eval31
#print axioms actualNodeBoothFreeProjIncl31
#print axioms actualNodeBoothCutRegular_dataE31
end HigherReconstruction.ResidueDual.Node
