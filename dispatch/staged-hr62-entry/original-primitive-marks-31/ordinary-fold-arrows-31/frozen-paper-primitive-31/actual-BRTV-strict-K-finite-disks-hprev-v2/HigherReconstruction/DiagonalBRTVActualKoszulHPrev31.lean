import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31

/-! Read the already existing h of an arbitrary strict bounded
K-module in the previous literal cochain degree, and no others.
These degree identities feed the genuine free extension. -/
noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I} (A : KoszulBounded31 F)

def actualKoszulHPrev31 (i : ℤ) : A.base.cochain.X (i+1) →ₗ[P k I] A.base.cochain.X i :=
  (castComponent A.base (preDegree i (-1))).comp (A.action.h (i+1))

theorem actualKoszulHPrev_dplus31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    A.base.cochain.d i (actualKoszulHPrev31 A i x) +
      actualKoszulHPrev31 A (i+1) (A.base.cochain.d (i+1) x) = F • x := by
  let e : target (i+1) (-1) = i := preDegree i (-1)
  let e' : target (i+1) (-1)+1 = i+1 := congrArg (fun j : ℤ => j+1) e
  let b : A.base.cochain.X (i+1) := actualKoszulHPrev31 A (i+1) (A.base.cochain.d (i+1) x)
  have hcast : A.base.cochain.d i (castComponent A.base e (A.action.h (i+1) x)) =
      castComponent A.base e' (A.base.cochain.d (target (i+1) (-1)) (A.action.h (i+1) x)) :=
    castComponent_d A.base e (A.action.h (i+1) x)
  have hsum : castComponent A.base e' (A.base.cochain.d (target (i+1) (-1)) (A.action.h (i+1) x)) + b =
      F • x := by
    simpa only [delta_eval,show degreeSign (P k I) (-1) = -1 by simp [degreeSign],
      neg_one_smul,sub_neg_eq_add] using (LinearMap.congr_fun (congrFun A.action.dh (i+1)) x)
  exact (congrArg (fun z : A.base.cochain.X (i+1) => z+b) hcast).trans hsum

theorem actualKoszulHPrev_h_zero31 (i : ℤ) (x : A.base.cochain.X (i+1)) :
    A.action.h i (actualKoszulHPrev31 A i x) = 0 := by
  have hz : castComponent A.base (compDegree (i+1) (-1) (-1))
      (A.action.h (target (i+1) (-1)) (A.action.h (i+1) x)) = 0 :=
    LinearMap.congr_fun (congrFun A.action.hsq (i+1)) x
  have e : target (i+1) ((-1)+(-1)) = target i (-1) := by
    simp only [target_eq]
    omega
  have hc := congrArg (castComponent A.base e) hz
  rw [castComponent_trans,map_zero] at hc
  let e₀ : target (i+1) (-1) = i := preDegree i (-1)
  change A.action.h i (castComponent A.base e₀ (A.action.h (i+1) x)) = 0
  have hh : A.action.h i (castComponent A.base e₀ (A.action.h (i+1) x)) =
      castComponent A.base (congrArg (fun t : ℤ => target t (-1)) e₀)
        (A.action.h (target (i+1) (-1)) (A.action.h (i+1) x)) :=
    homogeneous_cast (X:=A.base) (Y:=A.base) (q:=(-1)) A.action.h e₀ (A.action.h (i+1) x)
  exact hh.trans hc

theorem actualKoszulHPrev_at_hIndex31 (i : ℤ) (h : i = target i (-1)+1) (x : A.base.cochain.X i) :
    actualKoszulHPrev31 A (target i (-1)) (castComponent A.base h x) = A.action.h i x := by
  change castComponent A.base (preDegree (target i (-1)) (-1))
    (A.action.h (target i (-1)+1) (castComponent A.base h x)) = A.action.h i x
  rw [homogeneous_cast]
  exact castComponent_trans A.base (congrArg (fun t : ℤ => target t (-1)) h)
    (preDegree (target i (-1)) (-1)) (A.action.h i x)

#print axioms actualKoszulHPrev31
#print axioms actualKoszulHPrev_dplus31
#print axioms actualKoszulHPrev_h_zero31
#print axioms actualKoszulHPrev_at_hIndex31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
