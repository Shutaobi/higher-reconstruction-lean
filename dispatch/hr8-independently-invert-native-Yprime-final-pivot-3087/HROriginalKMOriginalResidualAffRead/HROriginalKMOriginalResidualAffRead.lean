import HROriginalKMOriginalResidualOffRecover

/-! The universal two-generator presentation of a residual pivot,
with the two old coordinate reads stated once for arbitrary rings.
This is used for the genuine endpoint pivots on D(X′) and D(Y′). -/

noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualAffRead

open W4Universal HROriginalResidualOffRecover
universe u
variable (K : Type u) [Field K] (r : Fin 5)
variable {S : Type u} [CommRing S]

local instance affReadOldRing : CommRing (OldVChart K) := Ideal.Quotient.commRing (oldVChartIdeal K)
local instance affReadPivotRing : CommRing (EAt K r) := Ideal.Quotient.commRing (pivotAtIdeal K r)

private def pivotVar (x y : S) : Bool → S
  | false => x
  | true => y

private def pivotEval (f : Cartan K →+* S) (x y : S) : PivotPoly K →+* S :=
  MvPolynomial.eval₂Hom f (pivotVar x y)

private theorem pivotEval_kills (f : Cartan K →+* S) (x y : S) (h : x * y = f (ell K r)) :
    pivotAtIdeal K r ≤ RingHom.ker (pivotEval K f x y) := by
  refine Ideal.span_le.mpr ?_
  intro a ha
  have e : a = MvPolynomial.X false * MvPolynomial.X true - MvPolynomial.C (ell K r) :=
    Set.mem_singleton_iff.mp ha
  rw [e]
  apply RingHom.mem_ker.mpr
  simp only [pivotEval, map_mul, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, pivotVar, h, sub_self]

def residualAffineRead (f : Cartan K →+* S) (x y : S) (h : x * y = f (ell K r)) :
    EAt K r →+* S :=
  Ideal.Quotient.lift (pivotAtIdeal K r) (pivotEval K f x y)
    (fun _ ha => RingHom.mem_ker.mp (pivotEval_kills K r f x y h ha))

theorem residualAffineRead_C (f : Cartan K →+* S) (x y : S) (h : x * y = f (ell K r)) (a : Cartan K) :
    residualAffineRead K r f x y h (eAtCoeff K r a) = f a := by
  simp only [residualAffineRead, eAtCoeff, eAtMk, RingHom.comp_apply,
    Ideal.Quotient.lift_mk, pivotEval, MvPolynomial.eval₂Hom_C]

theorem residualAffineRead_P (f : Cartan K →+* S) (x y : S) (h : x * y = f (ell K r)) :
    residualAffineRead K r f x y h (pAt K r) = x := by
  simp only [residualAffineRead, pAt, eAtMk, Ideal.Quotient.lift_mk,
    pivotEval, MvPolynomial.eval₂Hom_X', pivotVar]

theorem residualAffineRead_Q (f : Cartan K →+* S) (x y : S) (h : x * y = f (ell K r)) :
    residualAffineRead K r f x y h (qAt K r) = y := by
  simp only [residualAffineRead, qAt, eAtMk, Ideal.Quotient.lift_mk,
    pivotEval, MvPolynomial.eval₂Hom_X', pivotVar]

theorem residualAffineRead_ext (f g : EAt K r →+* S)
    (hc : ∀ a, f (eAtCoeff K r a) = g (eAtCoeff K r a))
    (hp : f (pAt K r) = g (pAt K r)) (hq : f (qAt K r) = g (qAt K r)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · exact hc
  · intro j
    cases j
    · exact hp
    · exact hq

theorem residualAffineRead_fromOld (f : OldVChart K →+* S) (x y : S)
    (h : x * y = (f.comp (oldVCoeff K)) (ell K r))
    (hx : f (offPivotAlpha K r) * x = f (oldVX K))
    (hy : y * f (offPivotBeta K r) = f (oldVY K)) :
    (residualAffineRead K r (f.comp (oldVCoeff K)) x y h).comp (oldToResidual K r) = f := by
  let m := residualAffineRead K r (f.comp (oldVCoeff K)) x y h
  have hα : m (oldToResidual K r (offPivotAlpha K r)) = f (offPivotAlpha K r) := by
    rw [offPivotAlpha_reads, offPivotAlpha]
    simp only [m, map_neg, map_mul, map_ofNat, residualAffineRead_C, RingHom.comp_apply]
  have hβ : m (oldToResidual K r (offPivotBeta K r)) = f (offPivotBeta K r) := by
    rw [offPivotBeta_reads, offPivotBeta]
    exact residualAffineRead_C K r (f.comp (oldVCoeff K)) x y h _
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext
  · intro a
    change m (oldToResidual K r (oldVCoeff K a)) = f (oldVCoeff K a)
    rw [oldToResidual_C]
    exact residualAffineRead_C K r (f.comp (oldVCoeff K)) x y h a
  · intro j
    cases j
    · change m (oldToResidual K r (oldVX K)) = f (oldVX K)
      rw [offPivotX_reads, map_mul, hα, show m (pAt K r) = x from residualAffineRead_P K r _ _ _ h]
      exact hx
    · change m (oldToResidual K r (oldVY K)) = f (oldVY K)
      rw [offPivotY_reads, map_mul, hβ, show m (qAt K r) = y from residualAffineRead_Q K r _ _ _ h]
      exact hy

#print axioms residualAffineRead_C
#print axioms residualAffineRead_P
#print axioms residualAffineRead_Q
#print axioms residualAffineRead_ext
#print axioms residualAffineRead_fromOld

end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalResidual.HROriginalResidualAffRead
