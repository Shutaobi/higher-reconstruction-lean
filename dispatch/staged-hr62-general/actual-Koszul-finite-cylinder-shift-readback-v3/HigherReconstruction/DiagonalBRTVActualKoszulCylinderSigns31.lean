import HigherReconstruction.DiagonalBRTVActualKoszulBoundedShift31

/-! A genuine degree -1 homotopy, viewed on A[1], has the two
pointwise equations needed to extend it across the actual K-cylinder.
The differential equation and strict ε-linearity are read with the
same original degree signs and transports. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian DiagonalTower BoundedCoh CategoryTheory
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable {A B : KoszulBounded31 F}

theorem nativeKoszul_homogeneous_cast31 {p i j : ℤ} (a : Homogeneous A.base B.base p)
    (e : i=j) (x : A.base.cochain.X i) :
    a j (castComponent A.base e x) =
      castComponent B.base (congrArg (fun t : ℤ => target t p) e) (a i x) := by
  cases e
  rfl

def nativeNegativeFromShift31 (η : Homogeneous A.base B.base (-1)) (i : ℤ) :
    A.base.cochain.X (i+1) →ₗ[P k I] B.base.cochain.X i :=
  (castComponent B.base (preDegree i (-1))).comp (η (i+1))

theorem nativeNegativeFromShift_d31 (η : Homogeneous A.base B.base (-1))
    (f g : A ⟶ B)
    (h : ∀ i (x : A.base.cochain.X i), delta (-1) η i x = f.val.app i x - g.val.app i x)
    (i : ℤ) (u : A.base.cochain.X (i+1)) :
    B.base.cochain.d i (nativeNegativeFromShift31 η i u) +
      nativeNegativeFromShift31 η (i+1) (A.base.cochain.d (i+1) u) =
        f.val.app (i+1) u - g.val.app (i+1) u := by
  let e : target (i+1) (-1) = i := preDegree i (-1)
  let e' : target (i+1) (-1)+1 = i+1 := congrArg (fun j : ℤ => j+1) e
  let b : B.base.cochain.X (i+1) := nativeNegativeFromShift31 η (i+1) (A.base.cochain.d (i+1) u)
  have hcast : B.base.cochain.d i (castComponent B.base e (η (i+1) u)) =
      castComponent B.base e' (B.base.cochain.d (target (i+1) (-1)) (η (i+1) u)) :=
    castComponent_d B.base e (η (i+1) u)
  have hsum : castComponent B.base e' (B.base.cochain.d (target (i+1) (-1)) (η (i+1) u)) + b =
      f.val.app (i+1) u - g.val.app (i+1) u := by
    simpa only [delta_eval,show degreeSign (P k I) (-1) = -1 by simp [degreeSign],
      neg_one_smul,sub_neg_eq_add] using h (i+1) u
  exact (congrArg (fun z : B.base.cochain.X (i+1) => z+b) hcast).trans hsum

theorem nativeNegativeFromShift_h31 (η : Homogeneous A.base B.base (-1))
    (h : ∀ i (x : A.base.cochain.X i), η (target i (-1)) (A.action.h i x) =
      - B.action.h (target i (-1)) (η i x))
    (i : ℤ) (u : A.base.cochain.X (i+1)) :
    nativeNegativeFromShift31 η (target i (-1)) (A.nativeKoszulShiftH31 1 i u) =
      B.action.h i (nativeNegativeFromShift31 η i u) := by
  let e : target (i+1) (-1) = target i (-1)+1 := by
    simp only [target_eq]
    omega
  change castComponent B.base (preDegree (target i (-1)) (-1))
      (η (target i (-1)+1)
        (degreeSign (P k I) 1 • castComponent A.base e (A.action.h (i+1) u))) =
    B.action.h i (castComponent B.base (preDegree i (-1)) (η (i+1) u))
  rw [map_smul,nativeKoszul_homogeneous_cast31,h,map_smul,castComponent_trans,map_neg,
    show degreeSign (P k I) 1 = -1 by simp [degreeSign],neg_one_smul,neg_neg]
  let eB : target (i+1) (-1) = i := preDegree i (-1)
  exact (action_h_cast31 B (i:=target (i+1) (-1)) (j:=i) eB (η (i+1) u)).symm

#print axioms nativeKoszul_homogeneous_cast31
#print axioms nativeNegativeFromShift_d31
#print axioms nativeNegativeFromShift_h31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
