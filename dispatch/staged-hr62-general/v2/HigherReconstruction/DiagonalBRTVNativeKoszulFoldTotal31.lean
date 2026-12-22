import HigherReconstruction.DiagonalBRTVNativeKoszulCategory31
import Mathlib.Algebra.DirectSum.Module

/-! The actual total carrier of a strict bounded K(P,F)-module and
the folded curved operator on it. Every integer component still injects
into the finite-support sum; none of the d or h identities are weakened. -/

noncomputable section
open scoped DirectSum
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
open FormalDiagonalHessian BoundedCoh
universe u
variable {k I : Type u} [Field k] {F : P k I}
variable (A : KoszulBounded31 F)
set_option maxHeartbeats 950000
set_option maxRecDepth 4300
set_option synthInstance.maxHeartbeats 160000

abbrev foldTotalCarrier31 := ⨁ i : ℤ, A.base.cochain.X i

abbrev foldTotalIn31 (i : ℤ) : A.base.cochain.X i →ₗ[P k I] foldTotalCarrier31 A :=
  DirectSum.lof (P k I) ℤ (fun i => A.base.cochain.X i) i

theorem foldTotalIn_cast31 {i j : ℤ} (e : i=j) (x : A.base.cochain.X i) :
    foldTotalIn31 A j (castComponent A.base e x) = foldTotalIn31 A i x := by
  subst j
  rfl

def foldTotalD31 : Module.End (P k I) (foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 A (i+1)).comp (A.base.cochain.d i)

def foldTotalH31 : Module.End (P k I) (foldTotalCarrier31 A) :=
  DirectSum.toModule (P k I) ℤ _ fun i => (foldTotalIn31 A (target i (-1))).comp (A.action.h i)

theorem foldTotalD_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldTotalD31 A (foldTotalIn31 A i x) = foldTotalIn31 A (i+1) (A.base.cochain.d i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 A (j+1)).comp (A.base.cochain.d j)) i x

theorem foldTotalH_on31 (i : ℤ) (x : A.base.cochain.X i) :
    foldTotalH31 A (foldTotalIn31 A i x) = foldTotalIn31 A (target i (-1)) (A.action.h i x) :=
  DirectSum.toModule_lof (R:=P k I) (M:=fun j : ℤ => A.base.cochain.X j)
    (φ:=fun j => (foldTotalIn31 A (target j (-1))).comp (A.action.h j)) i x

theorem foldTotalD_square31 : (foldTotalD31 A).comp (foldTotalD31 A) = 0 := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalD31 A (foldTotalD31 A (foldTotalIn31 A i x)) = 0
  rw [foldTotalD_on31,foldTotalD_on31,A.base.cochain.dd,map_zero]

theorem foldTotalH_square31 : (foldTotalH31 A).comp (foldTotalH31 A) = 0 := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalH31 A (foldTotalH31 A (foldTotalIn31 A i x)) = 0
  rw [foldTotalH_on31,foldTotalH_on31]
  have h : compose A.action.h A.action.h i x = 0 :=
    congrArg (fun g : Homogeneous A.base A.base (-2) => g i x) A.action.hsq
  rw [compose_eval] at h
  have hc := foldTotalIn_cast31 A (compDegree i (-1) (-1))
    (A.action.h (target i (-1)) (A.action.h i x))
  have hh := congrArg (foldTotalIn31 A (target i (-2))) h
  exact hc.symm.trans (hh.trans (foldTotalIn31 A (target i (-2))).map_zero)

theorem foldTotalDh31 :
    (foldTotalD31 A).comp (foldTotalH31 A) + (foldTotalH31 A).comp (foldTotalD31 A) =
      F • LinearMap.id := by
  apply DirectSum.linearMap_ext (P k I)
  intro i
  apply LinearMap.ext
  intro x
  change foldTotalD31 A (foldTotalH31 A (foldTotalIn31 A i x)) +
      foldTotalH31 A (foldTotalD31 A (foldTotalIn31 A i x)) = F • foldTotalIn31 A i x
  rw [foldTotalH_on31,foldTotalD_on31,foldTotalD_on31,foldTotalH_on31]
  have h : (show A.base.cochain.X i from delta (-1) A.action.h i x) = F • x :=
    congrArg (fun g : Homogeneous A.base A.base 0 => g i x) A.action.dh
  have h' : (show A.base.cochain.X i from delta (-1) A.action.h i x) =
      castComponent A.base (postDegree i (-1)) (A.base.cochain.d (target i (-1)) (A.action.h i x)) +
        castComponent A.base (preDegree i (-1)) (A.action.h (i+1) (A.base.cochain.d i x)) := by
    rw [delta_eval]
    change _ - (-1:P k I) • _ = _
    rw [neg_smul,one_smul,sub_neg_eq_add]
  have hh := congrArg (foldTotalIn31 A i) (h'.symm.trans h)
  rw [map_add] at hh
  have hc := congrArg₂ (· + ·)
    (foldTotalIn_cast31 A (postDegree i (-1)) (A.base.cochain.d (target i (-1)) (A.action.h i x)))
    (foldTotalIn_cast31 A (preDegree i (-1)) (A.action.h (i+1) (A.base.cochain.d i x)))
  exact hc.symm.trans (hh.trans (map_smul (foldTotalIn31 A i) F x))

def foldTotalCurved31 : Module.End (P k I) (foldTotalCarrier31 A) :=
  foldTotalD31 A + foldTotalH31 A

theorem foldTotal_curvature31 :
    (foldTotalCurved31 A).comp (foldTotalCurved31 A) = F • LinearMap.id := by
  rw [foldTotalCurved31,LinearMap.add_comp,LinearMap.comp_add,LinearMap.comp_add,
    foldTotalD_square31,foldTotalH_square31,zero_add,add_zero]
  exact foldTotalDh31 A

#print axioms foldTotalD_on31
#print axioms foldTotalH_on31
#print axioms foldTotalD_square31
#print axioms foldTotalH_square31
#print axioms foldTotalDh31
#print axioms foldTotal_curvature31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.KoszulBounded31
end
