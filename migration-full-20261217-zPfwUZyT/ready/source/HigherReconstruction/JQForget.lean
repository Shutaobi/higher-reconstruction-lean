import HigherReconstruction.JQTransfer

/-!
# Forgetting the source label and recovering it are inverse operations

This is an equivalence on data, not only two implications about existence.
-/
noncomputable section
namespace HigherReconstruction.PeifferBar.NCCR
open BarTriangular BarCoderivation BarVariation BarMarked
  BarBianchi BarDesuspension BarStageRestriction BarNormalizedDefect
  BarConcreteLifting HHBarMap HHArityCone
open HHPrimitive HHPrimitive.COS
universe u
variable {k R I : Type u} [Field k] [Ring R] [Algebra k R]
  {U : Model k I R}
set_option maxHeartbeats 1100000
set_option maxRecDepth 5100
set_option synthInstance.maxHeartbeats 170000

open PeifferLinear PeifferBridge TwoTerm Adjoined
variable {Λ : Type u} [Ring Λ] [Algebra k Λ] (W : HAdjoin.Data k Λ)
  [Nontrivial W.words.fragment.H0]

namespace Input

def forget (T : NCCR.Transfer (presentation W)) : Input W where
  J := T.J
  g := T.M.g
  unit := T.M.u
  m := T.M.m
  grade := T.M.grade
  unitGrade := T.M.unitGrade
  minimal := T.m
  unitLeft := T.M.unitLeft
  unitRight := T.M.unitRight
  unitHigher := T.M.unitHigher
  square := T.M.square
  f := T.t.f
  weight := T.t.grade
  strict := T.t.strict
  commute := T.t.amap
  qi := (Unary.bijective_iff _).mp T.qi

theorem restore (T : NCCR.Transfer (presentation W)) :
    transfer W (forget W T) = T := by
  have e : ((Adjoined.basis W).model (Adjoined.augmentation W)).proj.comp (unary T.t.f) = T.M.proj :=
    LinearMap.ext (transition_proj T.t)
  cases T with
  | mk J M t q m c =>
    cases t with
    | mk f wt st i0 comm =>
      cases M with
      | mk g unit op proj nonpos grade unitGrade unitUnary left right higher one kill un pair sq =>
        change ((Adjoined.basis W).model (Adjoined.augmentation W)).proj.comp (unary f) = proj at e
        subst proj
        rfl

def equivalence : Input W ≃ NCCR.Transfer (presentation W) where
  toFun := transfer W
  invFun := forget W
  left_inv _ := rfl
  right_inv := restore W

#print axioms forget
#print axioms restore
#print axioms equivalence
end Input
end HigherReconstruction.PeifferBar.NCCR
