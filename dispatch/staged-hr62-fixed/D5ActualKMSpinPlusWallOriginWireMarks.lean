import D5ActualKMSpinPlusWallWirePoint
import D5ActualKMSpinPlusWallCartanOrigin
import HROriginalKMClosedWireOriginScalar

/-! Specialize the actual fifth contraction point at the old Cartan
origin. Read its ground field and every original Wire mark. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open Polynomial HROriginalWireBase HROriginalKMClosedWireOrigin
universe u
variable (K : Type u) [Field K]

def actualKMSpinPlusWallOriginWirePointRead : HROriginalWireBase.Surface K →+* K :=
  (actualKMSpinPlusWallCartanOrigin K).comp (actualKMSpinPlusWallWirePointRead K)

theorem actualKMSpinPlusWallOriginWirePoint_ground (a : K) :
    actualKMSpinPlusWallOriginWirePointRead K (originalWireGround K a) = a := by
  let B := ActualKMSpinPlusWallBase K
  change actualKMSpinPlusWallCartanOrigin K ((Polynomial.evalRingHom (0 : B))
    (actualKMSpinPlusWallVRawWireRead K (MvPolynomial.C (MvPolynomial.C a)))) = a
  rw [actualKMSpinPlusWallVRawWireRead_K, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  change (MvPolynomial.eval (fun _ : Fin 5 => (0 : K))) (MvPolynomial.C a) = a
  rw [MvPolynomial.eval_C]

private theorem actualKMSpinPlusWallOriginWirePoint_b (j : Fin 5) :
    actualKMSpinPlusWallCartanOrigin K (actualKMSpinPlusB K j) = 0 :=
  actualKMSpinPlusWallCartanOrigin_root K j

theorem actualKMSpinPlusWallOriginWirePoint_mark (p : Sum Bool (Option (Fin 5))) :
    actualKMSpinPlusWallOriginWirePointRead K (originalWireOriginMark K p) = 0 := by
  let B := ActualKMSpinPlusWallBase K
  let g := actualKMSpinPlusWallCartanOrigin K
  let f := actualKMSpinPlusWallVRawWireRead K
  let ev := Polynomial.evalRingHom (0 : B)
  cases p with
  | inl j =>
    cases j
    · change g (ev (f (firstUProdX K))) = 0
      rw [actualKMSpinPlusWallVRawWireRead_X, Polynomial.coe_evalRingHom, Polynomial.eval_C, map_zero]
    · change g (ev (f (firstUProdY K))) = 0
      rw [actualKMSpinPlusWallVRawWireRead_Y, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      simp only [map_neg, map_mul, actualKMSpinPlusWallOriginWirePoint_b, zero_mul, neg_zero]
  | inr j =>
    cases j with
    | none =>
      change g (ev (f (MvPolynomial.C (oldUZ K)))) = 0
      rw [actualKMSpinPlusWallVRawWireRead_Z, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      simp only [map_neg,map_pow,actualKMSpinPlusWallOriginWirePoint_b,
        zero_pow (by decide : (2 : ℕ) ≠ 0),neg_zero]
    | some j =>
      change g (ev (f (MvPolynomial.C (oldURoot K j)))) = 0
      rw [actualKMSpinPlusWallVRawWireRead_root, Polynomial.coe_evalRingHom, Polynomial.eval_C]
      exact actualKMSpinPlusWallOriginWirePoint_b K j

#print axioms actualKMSpinPlusWallOriginWirePoint_ground
#print axioms actualKMSpinPlusWallOriginWirePoint_mark
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
