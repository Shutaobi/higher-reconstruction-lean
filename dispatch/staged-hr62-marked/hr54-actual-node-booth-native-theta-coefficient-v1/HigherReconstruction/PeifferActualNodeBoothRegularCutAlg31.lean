import HigherReconstruction.PeifferActualNodeBoothRegularCut31

/-! The actual left regular Λ-action on Λe, now bundled as the algebra
map obtained by the literal cut, with its unchanged R-scalar action.
Multiplication stays in the non-opposite coefficient order. -/
noncomputable section
namespace HigherReconstruction.ResidueDual.Node

universe u
variable (k : Type u) [Field k] [NeZero (2:k)]

abbrev ActualNodeBoothColumnEnd31 :=
  Module.End (ground k).R (ActualNodeBoothColumn31 k)

def actualNodeBoothRegularCutAlg31 :
    ActualNodeBoothLambda31 k →ₐ[(ground k).R] ActualNodeBoothColumnEnd31 k where
  toFun := actualNodeBoothCutRegular31 k
  map_zero' := by
    apply LinearMap.ext
    intro x
    apply (actualNodeBoothColumnEval31 k).injective
    change actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k 0 x) =
      actualNodeBoothColumnEval31 k (0 : ActualNodeBoothColumn31 k)
    rw [actualNodeBoothCutRegular_eval31,LinearMap.zero_apply,map_zero]
  map_add' a b := by
    apply LinearMap.ext
    intro x
    apply (actualNodeBoothColumnEval31 k).injective
    change actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k (a+b) x) =
      actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k a x + actualNodeBoothCutRegular31 k b x)
    calc
      _ = (a+b) (actualNodeBoothColumnEval31 k x) :=
        actualNodeBoothCutRegular_eval31 k (a+b) x
      _ = actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k a x) +
          actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k b x) :=
        (congrArg₂ (· + ·) (actualNodeBoothCutRegular_eval31 k a x)
          (actualNodeBoothCutRegular_eval31 k b x)).symm
      _ = _ := (map_add (actualNodeBoothColumnEval31 k) _ _).symm
  map_one' := by
    apply LinearMap.ext
    intro x
    apply (actualNodeBoothColumnEval31 k).injective
    exact actualNodeBoothCutRegular_eval31 k 1 x
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply (actualNodeBoothColumnEval31 k).injective
    change actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k (a*b) x) =
      actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k a (actualNodeBoothCutRegular31 k b x))
    calc
      _ = (a*b) (actualNodeBoothColumnEval31 k x) :=
        actualNodeBoothCutRegular_eval31 k (a*b) x
      _ = a (actualNodeBoothColumnEval31 k (actualNodeBoothCutRegular31 k b x)) :=
        congrArg (fun y => a y) (actualNodeBoothCutRegular_eval31 k b x).symm
      _ = _ := (actualNodeBoothCutRegular_eval31 k a (actualNodeBoothCutRegular31 k b x)).symm
  commutes' r := by
    apply LinearMap.ext
    intro x
    apply (actualNodeBoothColumnEval31 k).injective
    change actualNodeBoothColumnEval31 k
      (actualNodeBoothCutRegular31 k (algebraMap (ground k).R (ActualNodeBoothLambda31 k) r) x) =
      actualNodeBoothColumnEval31 k ((algebraMap (ground k).R (ActualNodeBoothColumnEnd31 k) r) x)
    rw [actualNodeBoothCutRegular_eval31,Module.algebraMap_end_apply,Module.algebraMap_end_apply,map_smul]

theorem actualNodeBoothRegularCutAlg_read31 (a : ActualNodeBoothLambda31 k) :
    actualNodeBoothRegularCutAlg31 k a = actualNodeBoothCutRegular31 k a := rfl

theorem actualNodeBoothRegularCut_kSmul31 (r : k) (a : ActualNodeBoothLambda31 k) :
    actualNodeBoothCutRegular31 k (r • a) =
      (algebraMap k (ground k).R r) • actualNodeBoothCutRegular31 k a := by
  have e : (algebraMap k (ground k).R r) • a = r • a :=
    IsScalarTower.algebraMap_smul (ground k).R r a
  rw [← e]
  exact (actualNodeBoothRegularCutAlg31 k).toLinearMap.map_smul (algebraMap k (ground k).R r) a

#print axioms actualNodeBoothRegularCutAlg31
#print axioms actualNodeBoothRegularCutAlg_read31
#print axioms actualNodeBoothRegularCut_kSmul31
end HigherReconstruction.ResidueDual.Node
