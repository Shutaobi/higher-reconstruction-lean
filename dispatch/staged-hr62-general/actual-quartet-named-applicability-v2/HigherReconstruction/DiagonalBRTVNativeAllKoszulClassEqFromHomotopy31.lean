import HigherReconstruction.DiagonalBRTVNativeAllKoszulStrictClassHomotopy31

/-! The converse strict homotopy read: a genuine native anti-ε homotopy
is precisely an element of the actual degree −1 Hom submodule. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open CategoryTheory FormalDiagonalHessian BoundedCoh PointRecovery.Morita
universe u
variable {k I : Type u} [Field k] {F : P k I}
open DiagonalClasses (cls cls_eq)
open DiagonalEnriched (boundary_at)

theorem nativeAllKoszulMinusOne_mem_of_anti31 {A B : KoszulBounded31 F}
    (t : Homogeneous A.base B.base (-1))
    (h : ∀ i (x : A.base.cochain.X i), t (target i (-1)) (A.action.h i x) =
      -B.action.h (target i (-1)) (t i x)) :
    t ∈ actualKoszulCohsHom31 A B (-1) := by
  apply (actualKoszulCohsHom_mem31 A B (-1) t).mpr
  rw [actualRegrade_self31,show degreeSign (P k I) (-1) = (-1 : P k I) by
    simp [degreeSign],neg_one_smul]
  funext i
  apply LinearMap.ext
  intro x
  change (compose t A.action.h i) x = -((compose B.action.h t i) x)
  rw [compose_eval,compose_eval,h i x] <;> exact map_neg _ _

theorem nativeAllKoszulStrictClass_eq_of_homotopy31 {A B : KoszulBounded31 F}
    (f g : A ⟶ B) (h : nativeKoszulHomotopyRel31 F f g) :
    Table.degreeZero (nativeAllKoszulSourceStrictCycle31 f) =
      Table.degreeZero (nativeAllKoszulSourceStrictCycle31 g) := by
  obtain ⟨t,hd,ha⟩ := h
  let D := actualCohsKLinearComplex31 A B
  let u := nativeAllKoszulSourceStrictCycle31 f
  let v := nativeAllKoszulSourceStrictCycle31 g
  let w : D.X ((-1:ℤ)+1) := u.val-v.val
  change cls D 0 u = cls D 0 v
  apply (cls_eq u v).mpr
  apply (boundary_at (D:=D) (n:=(-1:ℤ)) w).mpr
  refine ⟨⟨t,nativeAllKoszulMinusOne_mem_of_anti31 t ha⟩,Subtype.ext ?_⟩
  change delta (-1) t = u.val.val-v.val.val
  funext i
  apply LinearMap.ext
  intro x
  exact hd i x

#print axioms nativeAllKoszulMinusOne_mem_of_anti31
#print axioms nativeAllKoszulStrictClass_eq_of_homotopy31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
