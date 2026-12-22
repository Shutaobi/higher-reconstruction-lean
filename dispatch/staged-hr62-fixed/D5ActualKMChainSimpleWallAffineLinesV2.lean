import D5ActualKMChainSimpleWallParameter

/-! Real left and right affine lines in the original adjacent
V pivots over the literal simple-root wall. Their coordinate maps
descend the actual p*q=(v+b_r) relation, without using density
over the full Cartan base after the nonflat wall restriction. -/
noncomputable section
namespace HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
open W4Universal UniversalResidual
universe u
variable (K : Type u) [Field K]

def actualKMChainSimpleWallPivotIndex (j : Fin 4) : Bool → Fin 5
  | false => j.castSucc
  | true => j.succ

def actualKMChainSimpleWallPivotVariable (j : Fin 4) (right a : Bool) :
    Polynomial (ActualKMChainSimpleWallBase K j) :=
  if right = a then 0 else Polynomial.X

def actualKMChainSimpleWallPivotRaw (j : Fin 4) (right : Bool) :
    PivotPoly K →+* Polynomial (ActualKMChainSimpleWallBase K j) :=
  MvPolynomial.eval₂Hom (actualKMChainSimpleWallCoeff K j) (actualKMChainSimpleWallPivotVariable K j right)

theorem actualKMChainSimpleWallPivotRaw_C (j : Fin 4) (right : Bool) (a : W4Universal.Cartan K) :
    actualKMChainSimpleWallPivotRaw K j right (MvPolynomial.C a) = actualKMChainSimpleWallCoeff K j a := by
  simp only [actualKMChainSimpleWallPivotRaw, MvPolynomial.eval₂Hom_C]

theorem actualKMChainSimpleWallPivotRaw_X (j : Fin 4) (right a : Bool) :
    actualKMChainSimpleWallPivotRaw K j right (MvPolynomial.X a) = actualKMChainSimpleWallPivotVariable K j right a := by
  simp only [actualKMChainSimpleWallPivotRaw, MvPolynomial.eval₂Hom_X']

private theorem actualKMChainSimpleWallPivotRaw_kills (j : Fin 4) (right : Bool) :
    pivotAtIdeal K (actualKMChainSimpleWallPivotIndex j right) ≤
      RingHom.ker (actualKMChainSimpleWallPivotRaw K j right) := by
  apply Ideal.span_le.mpr
  intro z hz
  have h : z = MvPolynomial.X false * MvPolynomial.X true -
      MvPolynomial.C (ell K (actualKMChainSimpleWallPivotIndex j right)) :=
    Set.mem_singleton_iff.mp hz
  subst z
  apply RingHom.mem_ker.mpr
  have hp : actualKMChainSimpleWallPivotRaw K j right (MvPolynomial.X false) *
      actualKMChainSimpleWallPivotRaw K j right (MvPolynomial.X true) = 0 := by
    cases right <;> simp [actualKMChainSimpleWallPivotRaw_X, actualKMChainSimpleWallPivotVariable]
  have hℓ : actualKMChainSimpleWallCoeff K j (ell K (actualKMChainSimpleWallPivotIndex j right)) = 0 := by
    cases right
    · exact actualKMChainSimpleWallCoeff_left_factor K j
    · exact actualKMChainSimpleWallCoeff_right_factor K j
  rw [map_sub, map_mul, hp, actualKMChainSimpleWallPivotRaw_C, hℓ, sub_zero]

def actualKMChainSimpleWallPivotRead (j : Fin 4) (right : Bool) :
    EAt K (actualKMChainSimpleWallPivotIndex j right) →+* Polynomial (ActualKMChainSimpleWallBase K j) :=
  Ideal.Quotient.lift (pivotAtIdeal K (actualKMChainSimpleWallPivotIndex j right))
    (actualKMChainSimpleWallPivotRaw K j right)
    (fun _ hz => RingHom.mem_ker.mp (actualKMChainSimpleWallPivotRaw_kills K j right hz))

theorem actualKMChainSimpleWallPivotRead_coeff (j : Fin 4) (right : Bool) (a : W4Universal.Cartan K) :
    actualKMChainSimpleWallPivotRead K j right (eAtCoeff K (actualKMChainSimpleWallPivotIndex j right) a) =
      actualKMChainSimpleWallCoeff K j a := by
  simpa only [actualKMChainSimpleWallPivotRead, eAtCoeff, RingHom.comp_apply, eAtMk, Ideal.Quotient.lift_mk] using
    actualKMChainSimpleWallPivotRaw_C K j right a

theorem actualKMChainSimpleWallPivotRead_p (j : Fin 4) (right : Bool) :
    actualKMChainSimpleWallPivotRead K j right (pAt K (actualKMChainSimpleWallPivotIndex j right)) =
      actualKMChainSimpleWallPivotVariable K j right false := by
  simpa only [actualKMChainSimpleWallPivotRead, pAt, eAtMk, Ideal.Quotient.lift_mk] using
    actualKMChainSimpleWallPivotRaw_X K j right false

theorem actualKMChainSimpleWallPivotRead_q (j : Fin 4) (right : Bool) :
    actualKMChainSimpleWallPivotRead K j right (qAt K (actualKMChainSimpleWallPivotIndex j right)) =
      actualKMChainSimpleWallPivotVariable K j right true := by
  simpa only [actualKMChainSimpleWallPivotRead, qAt, eAtMk, Ideal.Quotient.lift_mk] using
    actualKMChainSimpleWallPivotRaw_X K j right true

#print axioms actualKMChainSimpleWallPivotRead
#print axioms actualKMChainSimpleWallPivotRead_coeff
#print axioms actualKMChainSimpleWallPivotRead_p
#print axioms actualKMChainSimpleWallPivotRead_q
end HigherReconstruction.D5Contact.Formal.Geometry.Affine.KMOverlap.UniversalSixth
end
