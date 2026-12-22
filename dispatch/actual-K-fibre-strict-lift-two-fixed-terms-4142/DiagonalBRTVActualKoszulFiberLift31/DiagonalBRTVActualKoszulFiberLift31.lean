import HigherReconstruction.DiagonalBRTVActualKoszulFiberProjection31

/-! A strict map g and a genuine negative K-homotopy of s g to
zero define a strict map into the actual fibre of s. The first
column is minus that homotopy. This is the precise lifting step
needed for source-denominator cancellation. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {X A B : KoszulBounded31 F} (s : A ⟶ B) (g : X ⟶ A)
variable (η : Homogeneous X.base B.base (-1))
variable (hD : ∀ i (x : X.base.cochain.X i), delta (-1) η i x = s.val.app i (g.val.app i x))
variable (hH : ∀ i (x : X.base.cochain.X i),
  η (target i (-1)) (X.action.h i x) = -B.action.h (target i (-1)) (η i x))

def nativeKoszulFiberLiftApp31 (i : ℤ) :
    X.base.cochain.X i →ₗ[P k I] (nativeKoszulFiber31 s).base.cochain.X i :=
  (-((castComponent B.base (target_eq i (-1))).comp (η i))).prod
    ((castComponent A.base (nativeKoszulFiberBackIndex31 i).symm).comp (g.val.app i))

theorem nativeKoszulFiberLiftApp_pair31 (i : ℤ) (x : X.base.cochain.X i) :
    nativeKoszulFiberLiftApp31 s g η i x = nativeKoszulFiberPair31 s i
      (-castComponent B.base (target_eq i (-1)) (η i x)) (g.val.app i x) := rfl

include hD in
theorem nativeKoszulFiberLift_comm31 (i : ℤ) (x : X.base.cochain.X i) :
    (nativeKoszulFiber31 s).base.cochain.d i (nativeKoszulFiberLiftApp31 s g η i x) =
      nativeKoszulFiberLiftApp31 s g η (i+1) (X.base.cochain.d i x) := by
  rw [nativeKoszulFiberLiftApp_pair31,nativeKoszulFiberLiftApp_pair31,nativeKoszulFiber_d_normal31]
  apply Prod.ext
  · have hd := hD i x
    rw [delta_eval,show degreeSign (P k I) (-1) = -1 by simp [degreeSign],
      neg_one_smul,sub_neg_eq_add] at hd
    let e₀ : target i (-1)+1=i := postDegree i (-1)
    let e₁ : target (i+1) (-1)=i := preDegree i (-1)
    have hl : -(castComponent B.base e₀
        (B.base.cochain.d (target i (-1)) (η i x))) + s.val.app i (g.val.app i x) =
      castComponent B.base e₁ (η (i+1) (X.base.cochain.d i x)) := by
        let z : B.base.cochain.X i := castComponent B.base e₀
          (B.base.cochain.d (target i (-1)) (η i x))
        let w : B.base.cochain.X i := castComponent B.base e₁
          (η (i+1) (X.base.cochain.d i x))
        have hd' : z+w=s.val.app i (g.val.app i x) := hd
        exact (congrArg (fun a : B.base.cochain.X i => -z+a) hd'.symm).trans
          (neg_add_cancel_left z w)
    have hm := congrArg (fun y => -(castComponent B.base (nativeKoszulFiberNextIndex31 i) y)) hl
    change -castComponent B.base (nativeKoszulFiberNextIndex31 i)
      (castComponent B.base (nativeKoszulFiberBackIndex31 i)
        (B.base.cochain.d (i+(-1)) (-(castComponent B.base (target_eq i (-1)) (η i x)))) +
        s.val.app i (g.val.app i x)) =
      -castComponent B.base (target_eq (i+1) (-1)) (η (i+1) (X.base.cochain.d i x))
    simpa only [map_neg,castComponent_d,castComponent_trans] using hm
  · exact congrArg (castComponent A.base (nativeKoszulFiberBackIndex31 (i+1)).symm) (g.val.comm i x)

include hH in
theorem nativeKoszulFiberLift_h31 (i : ℤ) (x : X.base.cochain.X i) :
    nativeKoszulFiberLiftApp31 s g η (target i (-1)) (X.action.h i x) =
      (nativeKoszulFiber31 s).action.h i (nativeKoszulFiberLiftApp31 s g η i x) := by
  rw [nativeKoszulFiberLiftApp_pair31,nativeKoszulFiberLiftApp_pair31,nativeKoszulFiber_h_normal31]
  apply Prod.ext
  · have hf := congrArg (fun z => -(castComponent B.base (target_eq (target i (-1)) (-1)) z)) (hH i x)
    change -castComponent B.base (target_eq (target i (-1)) (-1))
        (η (target i (-1)) (X.action.h i x)) =
      -castComponent B.base (nativeKoszulFiberHIndex31 i)
        (B.action.h (i+(-1)) (-(castComponent B.base (target_eq i (-1)) (η i x))))
    simpa only [map_neg,neg_neg,action_h_cast31,castComponent_trans] using hf
  · exact congrArg (castComponent A.base (nativeKoszulFiberBackIndex31 (target i (-1))).symm)
      (g.property i x)

def nativeKoszulFiberLift31 : X ⟶ nativeKoszulFiber31 s :=
  ⟨{app := nativeKoszulFiberLiftApp31 s g η, comm := nativeKoszulFiberLift_comm31 s g η hD},
      nativeKoszulFiberLift_h31 s g η hH⟩

theorem nativeKoszulFiberLift_projection31 :
    nativeKoszulFiberLift31 s g η hD hH ≫ nativeKoszulFiberProjection31 s = g := by
  apply hom_ext31
  intro i x
  exact nativeKoszulFiberProjection_pair31 s i _ (g.val.app i x)

#print axioms nativeKoszulFiberLift_comm31
#print axioms nativeKoszulFiberLift_h31
#print axioms nativeKoszulFiberLift_projection31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
