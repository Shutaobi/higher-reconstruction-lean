import HigherReconstruction.DiagonalBRTVCWOmegaFullDifferentialParts31
import HigherReconstruction.DiagonalBRTVBoundedHomSquare

/-! The strict ordinary Θ generator at every integer degree
commutes with the actual original full SY differential.
The exterior component vanishes by R-linearity at arity zero;
the internal component is exactly the native Hom commutator. -/

noncomputable section
namespace HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
open BoundedCoh (Homogeneous delta delta_eval castComponent postDegree preDegree target degreeSign)
open BoundedTheta (thetaHomogeneous thetaHomogeneous_positive)
open BoundedSingularHom (differential j)
open BoundedSingularInternal (internalLinear internal_first)
open BoundedSingularExterior (exteriorLinear exterior_first)
open BoundedInternal (internalSign internalSign_exact)
open BoundedExterior (exteriorCast exteriorSign)
universe u
variable (k : Type u) [Field k] {R : Type u} [CommRing R] [Algebra k R]
variable {A B : BoundedCoh R}

theorem thetaHomogeneous_internal31 (q : ℤ) (f : Homogeneous A B q) :
    BoundedInternal.internal k q (thetaHomogeneous k q f) = thetaHomogeneous k (q+1) (delta q f) := by
  funext p i
  cases p with
  | zero =>
    apply LinearMap.ext
    intro x
    have hd := delta_eval q f i x
    let a := castComponent B (postDegree i q) (B.cochain.d (target i q) (f i x))
    let b := castComponent B (preDegree i q) (f (i+1) (A.cochain.d i x))
    let V := stage k (B.term (target i (q+1))) 0
    let aK : V := a
    let bK : V := b
    let bR : V := (degreeSign R q • b : B.cochain.X (target i (q+1)))
    have hs : (internalSign k q 0 • bK : V) = bR := by
      change (internalSign k q 0 • bK : V) = (degreeSign R q • b : B.cochain.X (target i (q+1)))
      rw [internalSign_exact,Nat.cast_zero,add_zero]
      by_cases h : q%2=0
      · rw [if_pos h,degreeSign,if_pos h,one_smul,one_smul]
      · rw [if_neg h,degreeSign,if_neg h,neg_one_smul,neg_one_smul]
    change aK - (internalSign k q 0 • bK : V) = delta q f i x
    rw [hd]
    exact congrArg (fun z : V => aK-z) hs
  | succ p =>
    simp only [BoundedInternal.internal,thetaHomogeneous_positive,LinearMap.comp_zero,LinearMap.zero_comp,smul_zero,sub_zero]

theorem thetaHomogeneous_exterior_zero31 (q : ℤ) (f : Homogeneous A B q) :
    BoundedExterior.exterior k q (thetaHomogeneous k q f) = 0 := by
  funext p i
  cases p with
  | zero => rfl
  | succ p =>
    cases p with
    | zero =>
      let M := A.term i
      let N := B.term (target i q)
      have h : GenericTensorDescend.coface k R M (N:=N) 0 0 (thetaHomogeneous k q f 0 i) = 0 := by
        change GenericTransition.dZero k M (N:=N) 0 (atZero k (M:=M) (N:=N) (f i)) = 0
        rw [GenericZeroIngress.dZero_start]
        exact first_closed k (M:=M) (N:=N) (f i)
      change exteriorSign k q • (exteriorCast k B q 0 i).comp
        (GenericTensorDescend.coface k R M (N:=N) 0 0 (thetaHomogeneous k q f 0 i)) = 0
      rw [h,LinearMap.comp_zero,smul_zero]
    | succ p =>
      simp only [BoundedExterior.exterior,thetaHomogeneous_positive,map_zero,LinearMap.comp_zero,smul_zero,Pi.zero_apply]

theorem thetaHomogeneous_j_d31 (q : ℤ) (f : Homogeneous A B q) :
    differential k A B q (j k A B q 0 (thetaHomogeneous k q f)) =
      j k A B (q+1) 0 (thetaHomogeneous k (q+1) (delta q f)) := by
  rw [omegaFull_d_eq_parts31,LinearMap.add_apply,omegaInternalFull_j31,omegaExteriorFull_j31]
  change j k A B (q+1) 0
      (BoundedSingularInternal.internalStage k q 0 (thetaHomogeneous k q f)) +
    j k A B (q+1) 0 (BoundedSingularExterior.exteriorStage k q 0 (thetaHomogeneous k q f)) = _
  rw [internal_first,exterior_first,thetaHomogeneous_internal31,thetaHomogeneous_exterior_zero31,map_zero,add_zero]

#print axioms thetaHomogeneous_internal31
#print axioms thetaHomogeneous_exterior_zero31
#print axioms thetaHomogeneous_j_d31
end HigherReconstruction.Characteristic.K.HExt.Polar.BRTV.SYStalk.OmegaCup31
end
