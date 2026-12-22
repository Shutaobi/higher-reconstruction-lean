import HigherReconstruction.DiagonalBRTVActualKoszulFiberProjection31
import HigherReconstruction.DiagonalBRTVActualKoszulHomotopyQuotient31
import HigherReconstruction.DiagonalBRTVActualKoszulProd31

/-! On the genuine signed fibre, minus the original first projection
is a negative K-linear homotopy from s times the second projection
to zero. The boundary uses the same s, not some null map chosen in
the quotient. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F} (s : A ⟶ B)

def nativeKoszulFiberHom31 : Homogeneous (nativeKoszulFiber31 s).base B.base (-1) :=
  fun i => -((castComponent B.base (target_eq i (-1)).symm).comp (LinearMap.fst (P k I) _ _))

theorem nativeKoszulFiberHom_pair31 (i : ℤ) (b : B.base.cochain.X (i+(-1)))
    (a : A.base.cochain.X i) :
    nativeKoszulFiberHom31 s i (nativeKoszulFiberPair31 s i b a) =
      -castComponent B.base (target_eq i (-1)).symm b := rfl

theorem nativeKoszulFiberHom_delta31 (i : ℤ) (x : (nativeKoszulFiber31 s).base.cochain.X i) :
    delta (-1) (nativeKoszulFiberHom31 s) i x = s.val.app i (nativeKoszulFiberSnd31 s i x) := by
  rw [← nativeKoszulFiberPair_eta31 s i x,delta_eval,
    show degreeSign (P k I) (-1) = -1 by simp [degreeSign],neg_one_smul,sub_neg_eq_add]
  rw [nativeKoszulFiber_d_normal31,nativeKoszulFiberHom_pair31,nativeKoszulFiberHom_pair31,
    nativeKoszulFiberSnd_pair31]
  simp only [map_neg,neg_neg,castComponent_d,castComponent_trans]
  change -(castComponent B.base (nativeKoszulFiberBackIndex31 i)
      (B.base.cochain.d (i+(-1)) x.1)) +
    (castComponent B.base (nativeKoszulFiberBackIndex31 i)
      (B.base.cochain.d (i+(-1)) x.1) + s.val.app i (nativeKoszulFiberSnd31 s i x)) = _
  exact neg_add_cancel_left _ _

theorem nativeKoszulFiberHom_anti31 (i : ℤ) (x : (nativeKoszulFiber31 s).base.cochain.X i) :
    nativeKoszulFiberHom31 s (target i (-1)) ((nativeKoszulFiber31 s).action.h i x) =
      -B.action.h (target i (-1)) (nativeKoszulFiberHom31 s i x) := by
  rw [← nativeKoszulFiberPair_eta31 s i x,nativeKoszulFiber_h_normal31,
    nativeKoszulFiberHom_pair31,nativeKoszulFiberHom_pair31]
  simp only [map_neg,neg_neg,action_h_cast31,castComponent_trans]

theorem nativeKoszulFiber_projection_null31 :
    nativeKoszulHomotopyRel31 F (nativeKoszulFiberProjection31 s ≫ s)
      (nativeKoszulZero31 (A:=nativeKoszulFiber31 s) (B:=B)) := by
  refine ⟨nativeKoszulFiberHom31 s,?_,nativeKoszulFiberHom_anti31 s⟩
  intro i x
  change delta (-1) (nativeKoszulFiberHom31 s) i x = s.val.app i (nativeKoszulFiberSnd31 s i x) - (0 : B.base.cochain.X i)
  rw [sub_zero]
  exact nativeKoszulFiberHom_delta31 s i x

#print axioms nativeKoszulFiberHom_delta31
#print axioms nativeKoszulFiberHom_anti31
#print axioms nativeKoszulFiber_projection_null31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
