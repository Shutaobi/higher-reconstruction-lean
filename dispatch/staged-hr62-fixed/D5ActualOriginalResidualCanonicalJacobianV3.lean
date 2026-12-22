import D5ActualOriginalResidualRelativeJet
import Mathlib.Tactic.Ring

/-! Literal relative residual-volume Jacobians on all five
original old-v pivots. On D(X') or D(Y'), these say that the
hypersurface residue respectively dx'/x'∧dv or -dy'/y'∧dv
pulls back to dp∧dq. The determinant identities are proved
without dividing by x', y', p, q or a root factor. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
open W4Universal
open HigherReconstruction.D5ActualAffine
universe u
variable (K : Type u) [Field K] (r : Fin 5)

local instance residualJacobianRing : CommRing (EAt K r) :=
  Ideal.Quotient.commRing (pivotAtIdeal K r)

private theorem scaledPairProduct {A : Type u} [CommRing A] (c u du v dv : A) :
    let x : TrivSqZeroExt A A := TrivSqZeroExt.inl c
    let y : TrivSqZeroExt A A := (u,du)
    let z : TrivSqZeroExt A A := (v,dv)
    (x * y * z).snd = c * (u * dv + v * du) := by
  let i : TrivSqZeroExt A A := TrivSqZeroExt.inl c
  let a : TrivSqZeroExt A A := (u,du)
  let x : TrivSqZeroExt A A := i * a
  let y : TrivSqZeroExt A A := (v,dv)
  have f : x.fst = c * u := rfl
  have d : x.snd = c * du :=
    (actualJet_snd_mul (A := A) (x := i) (y := a)).trans (by
      change c * du + u * 0 = c * du
      rw [mul_zero, add_zero])
  change (x * y).snd = _
  calc
    _ = x.fst * dv + v * x.snd := actualJet_snd_mul (x := x) (y := y)
    _ = _ := by rw [f, d]; ring

theorem residualCartanRelativeJet_snd (w : EAt K r) (a : Cartan K) :
    (residualCartanRelativeJet K r w a).snd =
      w * (residualCartanRelativeJet K r 1 a).snd := by
  let d (j : Option (Fin 5)) : EAt K r := match j with
    | none => 1
    | some _ => 0
  let e (j : Option (Fin 5)) : EAt K r := match j with
    | none => w
    | some _ => 0
  have h : e = fun j => w * d j := by
    funext j
    cases j with
    | none => exact (mul_one w).symm
    | some k => exact (mul_zero w).symm
  change (actualMvJet (eAtCoeff K r) e a).snd = w * (actualMvJet (eAtCoeff K r) d a).snd
  rw [h,actualMvJet_snd_scale]

private theorem residualPivotRelativeJet_cartan_exact (dp dq : EAt K r) (a : Cartan K) :
    residualPivotRelativeJet K r dp dq (eAtCoeff K r a) =
      (eAtCoeff K r a, residualPivotRelativeVelocity K r dp dq *
        (residualCartanRelativeJet K r 1 a).snd) := by
  rw [residualPivotRelativeJet_C]
  exact TrivSqZeroExt.ext (actualMvJet_fst _ _ _)
    (residualCartanRelativeJet_snd K r (residualPivotRelativeVelocity K r dp dq) a)

theorem residualPivotRelativeJet_snd_x (dp dq : EAt K r) :
    (residualPivotRelativeJet K r dp dq (oldXAt K r)).snd =
      -(2 * (eAtCoeff K r (prefixAt K r) * dp +
        pAt K r * (residualPivotRelativeVelocity K r dp dq *
          (residualCartanRelativeJet K r 1 (prefixAt K r)).snd))) := by
  let F : EAt K r →+* PivotSqZero K r := residualPivotRelativeJet K r dp dq
  let a : Cartan K := prefixAt K r
  let u : EAt K r := eAtCoeff K r a
  let du : EAt K r := residualPivotRelativeVelocity K r dp dq *
    (residualCartanRelativeJet K r 1 a).snd
  have h₂ : F (2 : EAt K r) = TrivSqZeroExt.inl (2 : EAt K r) := map_natCast F 2
  let U : PivotSqZero K r := (u,du)
  let P : PivotSqZero K r := (pAt K r,dp)
  let D : PivotSqZero K r := TrivSqZeroExt.inl (2 : EAt K r)
  have ha : F u = U := residualPivotRelativeJet_cartan_exact K r dp dq a
  have hp : F (pAt K r) = P := residualPivotRelativeJet_P K r dp dq
  have hm : F (2 * u) = D * U :=
    (F.map_mul _ _).trans (congrArg₂ (fun x y : PivotSqZero K r => x * y) h₂ ha)
  have hx : F (oldXAt K r) = -(D * U * P) :=
    (F.map_neg _).trans (congrArg Neg.neg
      ((F.map_mul _ _).trans (congrArg₂ (fun x y : PivotSqZero K r => x * y) hm hp)))
  exact (congrArg TrivSqZeroExt.snd hx).trans
    (congrArg Neg.neg (scaledPairProduct 2 u du (pAt K r) dp))

theorem residualPivotRelativeJet_snd_y (dp dq : EAt K r) :
    (residualPivotRelativeJet K r dp dq (oldYAt K r)).snd =
      qAt K r * (residualPivotRelativeVelocity K r dp dq *
        (residualCartanRelativeJet K r 1 (suffixAt K r)).snd) + eAtCoeff K r (suffixAt K r) * dq := by
  let F : EAt K r →+* PivotSqZero K r := residualPivotRelativeJet K r dp dq
  let a : Cartan K := suffixAt K r
  let u : EAt K r := eAtCoeff K r a
  let du : EAt K r := residualPivotRelativeVelocity K r dp dq *
    (residualCartanRelativeJet K r 1 a).snd
  let U : PivotSqZero K r := (u,du)
  let Q : PivotSqZero K r := (qAt K r,dq)
  have ha : F u = U := residualPivotRelativeJet_cartan_exact K r dp dq a
  have hq : F (qAt K r) = Q := residualPivotRelativeJet_Q K r dp dq
  have hy : F (oldYAt K r) = Q * U :=
    (F.map_mul _ _).trans (congrArg₂ (fun x y : PivotSqZero K r => x * y) hq ha)
  exact (congrArg TrivSqZeroExt.snd hy).trans (actualJet_snd_mul (A := EAt K r) (x := Q) (y := U))

def residualPivotRelativeDP (x : EAt K r) : EAt K r :=
  (residualPivotRelativeJet K r 1 0 x).snd
def residualPivotRelativeDQ (x : EAt K r) : EAt K r :=
  (residualPivotRelativeJet K r 0 1 x).snd

theorem residualPivotRelativeDP_V :
    residualPivotRelativeDP K r (residualPivotV K r) = qAt K r := by
  unfold residualPivotRelativeDP
  rw [residualPivotRelativeJet_V]
  change qAt K r * 1 + pAt K r * 0 = qAt K r
  ring

theorem residualPivotRelativeDQ_V :
    residualPivotRelativeDQ K r (residualPivotV K r) = pAt K r := by
  unfold residualPivotRelativeDQ
  rw [residualPivotRelativeJet_V]
  change qAt K r * 0 + pAt K r * 1 = pAt K r
  ring

theorem actualResidualCanonicalJacobian_x :
    residualPivotRelativeDP K r (oldToResidual K r (oldVX K)) *
        residualPivotRelativeDQ K r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) -
      residualPivotRelativeDQ K r (oldToResidual K r (oldVX K)) *
        residualPivotRelativeDP K r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) =
      oldToResidual K r (oldVX K) := by
  rw [oldToResidual_X, residualPivotV_reads_original, residualPivotRelativeDP_V, residualPivotRelativeDQ_V]
  unfold residualPivotRelativeDP residualPivotRelativeDQ
  rw [residualPivotRelativeJet_snd_x, residualPivotRelativeJet_snd_x]
  unfold residualPivotRelativeVelocity oldXAt
  ring

theorem actualResidualCanonicalJacobian_y :
    residualPivotRelativeDP K r (oldToResidual K r (oldVY K)) *
        residualPivotRelativeDQ K r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) -
      residualPivotRelativeDQ K r (oldToResidual K r (oldVY K)) *
        residualPivotRelativeDP K r (oldToResidual K r (oldVCoeff K (MvPolynomial.X none))) =
      -oldToResidual K r (oldVY K) := by
  rw [oldToResidual_Y, residualPivotV_reads_original, residualPivotRelativeDP_V, residualPivotRelativeDQ_V]
  unfold residualPivotRelativeDP residualPivotRelativeDQ
  rw [residualPivotRelativeJet_snd_y, residualPivotRelativeJet_snd_y]
  unfold residualPivotRelativeVelocity oldYAt
  ring

#print axioms residualCartanRelativeJet_snd
#print axioms residualPivotRelativeJet_snd_x
#print axioms residualPivotRelativeJet_snd_y
#print axioms residualPivotRelativeDP_V
#print axioms residualPivotRelativeDQ_V
#print axioms actualResidualCanonicalJacobian_x
#print axioms actualResidualCanonicalJacobian_y
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual
end
