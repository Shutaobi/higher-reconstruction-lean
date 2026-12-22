import HigherReconstruction.DiagonalBRTVCWBoundedFirstY
import HigherReconstruction.DiagonalBRTVNativeHomotopyMinus
import HigherReconstruction.DiagonalBRTVCWDegreeZeroBoundary

/-! The actual first Yoneda H⁰ class of a native chain arrow is invariant
under the literal K^b relation. The boundary is the arity-zero Theta
of the very same degree -1 homogeneous native homotopy; no replacement
window or ordinary module-cohomology reader is involved. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYHomotopy
open CategoryTheory
open DiagonalTower (Cochain Chain)
open DiagonalClasses (cls_eq)
open DiagonalEnriched (boundaries boundary_at)
open BoundedCoh (Homogeneous target target_eq castComponent delta)
open BoundedTheta (Carrier thetaHomogeneous thetaHomogeneous_positive)
open BoundedFirstY (cochain thetaCycle thetaClass)
open BoundedCoh.NativeHomotopy (chainToKb chainToKb_map_eq_iff)
open BoundedCoh.NativeMinus (nativeHomotopic_has_delta)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

private theorem negPost (i : ℤ) : target i (-1) + 1 = i := by
  rw [target_eq]
  omega

private theorem negPre (i : ℤ) : target (i+1) (-1) = i := by
  rw [target_eq]
  omega

abbrev thetaMinus (h : Homogeneous A B (-1)) : Carrier k A B (-1) :=
  thetaHomogeneous k (A:=A) (B:=B) (-1) h

theorem internal_thetaMinus (h : Homogeneous A B (-1)) :
    BoundedInternal.internal k (A:=A) (B:=B) (-1) (thetaMinus k h) =
      thetaHomogeneous k (A:=A) (B:=B) 0 (delta (-1) h) := by
  funext p i
  cases p with
  | zero =>
    apply LinearMap.ext
    intro x
    let l : B.cochain.X i :=
      castComponent B (negPost i) (B.cochain.d (target i (-1)) (h i x))
    let r : B.cochain.X i :=
      castComponent B (negPre i) (h (i+1) (A.cochain.d i x))
    change (show stage k (B.term i) 0 from l) -
      (-1 : k) • (show stage k (B.term i) 0 from r) =
        (show stage k (B.term i) 0 from l - (-1 : R) • r)
    simp only [neg_one_smul]
  | succ p =>
    simp only [BoundedInternal.internal, thetaMinus, thetaHomogeneous_positive,
      LinearMap.comp_zero, LinearMap.zero_comp, smul_zero, sub_zero]

theorem exterior_thetaMinus (h : Homogeneous A B (-1)) :
    BoundedExterior.exterior k (A:=A) (B:=B) (-1) (thetaMinus k h) = 0 := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero =>
      change (-1 : k) • (BoundedExterior.exteriorCast k B (-1) 0 i).comp
          (GenericTransition.dZero k (A.term i) (N:=B.term (target i (-1))) 0
            (atZero k (M:=A.term i) (N:=B.term (target i (-1))) (h i))) = 0
      rw [GenericZeroIngress.dZero_at_actual, LinearMap.comp_zero, smul_zero]
    | succ p =>
      simp only [BoundedExterior.exterior, thetaMinus, thetaHomogeneous_positive, map_zero,
        LinearMap.comp_zero, smul_zero, Pi.zero_apply]

theorem differential_thetaMinus (h : Homogeneous A B (-1)) :
    BoundedFirstY.differential k (A:=A) (B:=B) (-1) (thetaMinus k h) =
      thetaHomogeneous k (A:=A) (B:=B) 0 (delta (-1) h) := by
  change BoundedInternal.internal k (A:=A) (B:=B) (-1) (thetaMinus k h) +
    BoundedExterior.exterior k (A:=A) (B:=B) (-1) (thetaMinus k h) = _
  rw [internal_thetaMinus, exterior_thetaMinus, add_zero]

private theorem thetaZero_sub (f g : Homogeneous A B 0) :
    thetaHomogeneous k (A:=A) (B:=B) 0 (f-g) =
      thetaHomogeneous k (A:=A) (B:=B) 0 f - thetaHomogeneous k (A:=A) (B:=B) 0 g := by
  funext p i
  cases p with
  | zero => exact map_sub (atZero k (M:=A.term i) (N:=B.term i)) (f i) (g i)
  | succ p => simp only [Pi.sub_apply, thetaHomogeneous_positive, sub_self]

private theorem boundary_at_zero (D : Cochain.{u,u} k) (x : D.X 0)
    (hx : ∃ z : D.X (-1), D.d (-1) z = x) : x ∈ boundaries D 0 := by
  obtain ⟨z,hz⟩ := hx
  exact (CWDegreeZeroBoundary.boundary_at_zero D x).2 ⟨z, heq_of_eq hz⟩

theorem thetaClass_eq_of_delta (f g : Chain A.cochain B.cochain)
    (h : Homogeneous A B (-1)) (hh : delta (-1) h = f.app - g.app) :
    thetaClass k (A:=A) (B:=B) f = thetaClass k (A:=A) (B:=B) g := by
  apply (cls_eq (thetaCycle k (A:=A) (B:=B) f) (thetaCycle k (A:=A) (B:=B) g)).2
  refine boundary_at_zero k (cochain k A B)
    ((thetaCycle k (A:=A) (B:=B) f).val - (thetaCycle k (A:=A) (B:=B) g).val)
    ⟨thetaMinus k h, ?_⟩
  calc
    _ = thetaHomogeneous k (A:=A) (B:=B) 0 (delta (-1) h) := differential_thetaMinus k h
    _ = thetaHomogeneous k (A:=A) (B:=B) 0 (f.app - g.app) :=
      congrArg (thetaHomogeneous k (A:=A) (B:=B) 0) hh
    _ = thetaHomogeneous k (A:=A) (B:=B) 0 f.app -
          thetaHomogeneous k (A:=A) (B:=B) 0 g.app :=
      thetaZero_sub k f.app g.app
    _ = _ := rfl

theorem thetaClass_eq_of_kb {f g : A ⟶ B}
    (h : (chainToKb R).map f = (chainToKb R).map g) :
    thetaClass k (A:=A) (B:=B) f = thetaClass k (A:=A) (B:=B) g := by
  obtain ⟨H, hH⟩ := nativeHomotopic_has_delta ((chainToKb_map_eq_iff f g).1 h)
  exact thetaClass_eq_of_delta k f g H hH

#print axioms differential_thetaMinus
#print axioms thetaClass_eq_of_delta
#print axioms thetaClass_eq_of_kb
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.BoundedFirstYHomotopy
end
