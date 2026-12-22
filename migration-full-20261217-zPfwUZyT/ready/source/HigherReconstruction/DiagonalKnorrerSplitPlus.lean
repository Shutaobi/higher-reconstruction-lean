import HigherReconstruction.DiagonalKnorrerSplitAxes
import HigherReconstruction.DiagonalKnorrerSplitRename
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar
open MvPowerSeries FormalDiagonalHessian Axis.Residual Axis.Residual.Small
open BRTV.Hyperbolic
namespace Split
universe u v w
variable {k : Type u} [Field k] {I : Type u} {J : Type w} [Fintype I] [DecidableEq I]
    [Fintype J] (A : Split k I J)
set_option maxHeartbeats 1000000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 145000

def plus : Split k (Plus I) (Option J) where
  y := A.plusY
  w := A.plusW
  o := A.plusO
  coord := A.plus_coord
  h := labelEquiv k A.restPlus A.h
  order := label_order A.restPlus A.order

def plus_residual : A.residual ≃ A.plus.residual := A.restPlus

theorem plus_h : Contact A.h A.plus.h :=
  ⟨labelEquiv k A.restPlus,1,isUnit_one, (one_mul _).symm⟩

theorem plus_o : A.plus.o.isSome = A.o.isSome := by
  change (A.o.map (Sum.inl : I → Plus I)).isSome = _
  cases A.o <;> rfl

theorem plus_inline (x : MvPowerSeries A.residual k) :
    inlineP k A.extraAxes (labelEquiv k A.restPlus x) =
      incl (inlineP k (axes A.y A.w A.o) x) := by
  change inlineP k _ (labelSubst k A.restPlus x) = _
  rw [inlineP,inlineP,incl,labelSubst,substAlgHom_apply,substAlgHom_apply,
    substAlgHom_apply,substAlgHom_apply,
    subst_comp_subst_apply (label_safe A.restPlus) (safeIn k A.extraAxes),
    subst_comp_subst_apply (safeIn k (axes A.y A.w A.o)) old_ok]
  have e : (fun i => MvPowerSeries.subst (variablesIn k A.extraAxes)
      (X (A.restPlus i) : MvPowerSeries (Rest A.extraAxes) k)) =
      (fun i => MvPowerSeries.subst (old (I:=I) (k:=k)) (variablesIn k (axes A.y A.w A.o) i)) := by
    funext i
    rw [subst_X (safeIn k A.extraAxes),variablesIn,variablesIn,subst_X old_ok]
    rfl
  rw [e]

theorem plus_quad : quadratic k A.plusO = incl (quadratic k A.o) := by
  unfold plusO
  cases A.o with
  | none => exact (map_zero _).symm
  | some i =>
    change X (Sum.inl i) * X (Sum.inl i) = incl (X i * X i)
    rw [map_mul,incl_X]
    rfl

theorem plus_prod :
    (∑ j, (X (A.plusY j) : MvPowerSeries (Plus I) k) * X (A.plusW j)) =
      pair false * pair true + incl (∑ j, X (A.y j) * X (A.w j)) := by
  rw [Fintype.sum_option,map_sum]
  simp only [map_mul,incl_X]
  rfl

theorem plus_potential : A.plus.potential = BRTV.Hyperbolic.add A.potential := by
  change (∑ j, (X (A.plusY j) : MvPowerSeries (Plus I) k) * X (A.plusW j))
    + quadratic k A.plusO + inlineP k A.extraAxes (labelEquiv k A.restPlus A.h) = _
  rw [plus_prod,plus_quad,plus_inline,BRTV.Hyperbolic.add,potential,splitF,map_add,map_add]
  abel

#print axioms plus_residual
#print axioms plus_h
#print axioms plus_o
#print axioms plus_inline
#print axioms plus_potential

end Split
end HigherReconstruction.Characteristic.K.HExt.Polar
end

